//! Static 4-bit effect summary for Simplicity combinator nodes.
//!
//! Safety invariants (mirrored in `lean/SimplicityOpt/Effects.lean`):
//! - Any jet NOT on the verified-total Core jet allowlist defaults to `may_fail = true`.
//! - All Elements/Bitcoin environment jets default to `may_fail = true, reads_env = true`.
//! - `sha_256_ctx_8_add_*` and `sha_256_ctx_8_finalize` can return `false` on malformed
//!   `Ctx8` inputs (verified in `upstream/simplicity/C/jets.c:1255,1362,1378`), so they
//!   are conservatively marked `may_fail = true`!
//! - `Witness`, `AssertL`, `AssertR`, `Disconnect`, and `Fail` are strictly tracked so
//!   no rewrite ever drops or duplicates a witness or failure effect.

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Effects {
    pub may_fail: bool,
    pub reads_env: bool,
    pub has_witness: bool,
    pub has_hidden: bool,
}

impl Effects {
    pub const PURE: Self = Self {
        may_fail: false,
        reads_env: false,
        has_witness: false,
        has_hidden: false,
    };

    pub const FAIL: Self = Self {
        may_fail: true,
        reads_env: false,
        has_witness: false,
        has_hidden: false,
    };

    pub const WITNESS: Self = Self {
        may_fail: false,
        reads_env: false,
        has_witness: true,
        has_hidden: false,
    };

    #[inline]
    pub fn union(self, other: Self) -> Self {
        Self {
            may_fail: self.may_fail || other.may_fail,
            reads_env: self.reads_env || other.reads_env,
            has_witness: self.has_witness || other.has_witness,
            has_hidden: self.has_hidden || other.has_hidden,
        }
    }

    /// True if dropping this sub-expression preserves exact semantics (including witness shape).
    #[inline]
    pub fn is_droppable(self) -> bool {
        !self.may_fail && !self.has_witness && !self.has_hidden
    }

    /// True if duplicating this sub-expression preserves exact semantics (never duplicates witnesses or fails).
    #[inline]
    pub fn is_duplicable(self) -> bool {
        !self.may_fail && !self.has_witness && !self.has_hidden
    }

    /// True if this node is a pure function of its input (no witness, no env, no failure).
    #[inline]
    pub fn is_pure_total(self) -> bool {
        !self.may_fail && !self.reads_env && !self.has_witness && !self.has_hidden
    }
}

/// Classify a jet name (`Jet::to_string()`).
///
/// Only Core jets verified in `upstream/simplicity/C/jets.c` to ALWAYS return `true`
/// are marked `may_fail = false`. Everything else defaults to `may_fail = true`.
pub fn jet_effects(jet_name: &str) -> Effects {
    // Strip optional module prefix if present (e.g. "core::add_32" -> "add_32").
    let name = jet_name.rsplit("::").next().unwrap_or(jet_name);

    // Explicitly total Core jets verified against C/jets.c:
    let total_core = matches!(
        name,
        "sha_256_iv" | "sha_256_block" | "sha_256_ctx_8_init"
        | "eq_256"
        | "multiply_64" | "full_multiply_64"
        | "divide_64" | "modulo_64" | "div_mod_64" | "divides_64"
    ) || is_total_prefix(name);

    if total_core {
        Effects::PURE
    } else {
        // Conservative default: assume any unknown / Elements / Bitcoin / sig / ctx8 / locktime jet
        // may fail and may read the transaction environment.
        let reads_env = !is_known_pure_env_free_fallible(name);
        Effects {
            may_fail: true,
            reads_env,
            has_witness: false,
            has_hidden: false,
        }
    }
}

fn is_known_pure_env_free_fallible(name: &str) -> bool {
    name == "verify"
        || name == "bip_0340_verify"
        || name == "check_sig_verify"
        || name.starts_with("sha_256_ctx_8_")
        || name == "decompress"
        || name.starts_with("fe_")
        || name.starts_with("scalar_")
        || name.starts_with("gej_")
        || name.starts_with("ge_")
        || name.starts_with("point_")
}

fn is_total_prefix(name: &str) -> bool {
    const PREFIXES: &[&str] = &[
        "low_",
        "high_",
        "complement_",
        "and_",
        "or_",
        "xor_",
        "maj_",
        "xor_xor_",
        "ch_",
        "some_",
        "all_",
        "eq_",
        "lt_",
        "le_",
        "min_",
        "max_",
        "median_",
        "full_left_shift_",
        "full_right_shift_",
        "leftmost_",
        "rightmost_",
        "left_pad_low_",
        "left_pad_high_",
        "left_extend_",
        "right_pad_low_",
        "right_pad_high_",
        "right_extend_",
        "left_shift_with_",
        "left_shift_",
        "right_shift_with_",
        "right_shift_",
        "left_rotate_",
        "right_rotate_",
        "one_",
        "is_zero_",
        "add_",
        "full_add_",
        "increment_",
        "full_increment_",
        "subtract_",
        "full_subtract_",
        "decrement_",
        "full_decrement_",
        "negate_",
        "multiply_",
        "full_multiply_",
        "divide_",
        "modulo_",
        "div_mod_",
        "divides_",
    ];
    PREFIXES.iter().any(|p| {
        if let Some(rest) = name.strip_prefix(p) {
            // Must be strictly numeric width suffixes (e.g. "8", "32", "8_16"),
            // rejecting e.g. "add_32_foo" or Elements asset jets.
            !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit() || b == b'_')
        } else {
            false
        }
    })
}
