//! The decisions of the kernel about universes, propositions, recursion and inequalities.

// Generated from verification/lean/Tautic/Policy.lean by Generate.lean. Do not change it by hand.

/// Whether a universe exists and has one above it.
#[inline]
pub(crate) fn level_ok(negative: bool, exhausted: bool) -> bool {
    !(negative || exhausted)
}

/// Whether a match on a type may give a value of the target universe.
#[inline]
pub(crate) fn elimination(source_prop: bool, target_prop: bool, singleton: bool) -> bool {
    (!source_prop || target_prop) || singleton
}

/// Whether a field of a proof carries no information.
#[inline]
pub(crate) fn singleton_field(proof: bool, forced: bool) -> bool {
    proof || forced
}

/// Whether a type is the usual type of truth values.
#[inline]
pub(crate) fn primitive_bool(small: bool, closed: bool, true_false: bool, false_true: bool) -> bool {
    (small && closed) && (true_false || false_true)
}

/// Whether a type is the usual equality.
#[inline]
pub(crate) fn primitive_eq(prop: bool, canonical_params: bool, canonical_index: bool, only_refl: bool) -> bool {
    (prop && canonical_params) && (canonical_index && only_refl)
}

/// Whether a field is structurally smaller.
#[inline]
pub(crate) fn recursive_child(same_family: bool, tracked: bool, recursive_field: bool) -> bool {
    (same_family && tracked) && recursive_field
}

/// Whether one inequality implies another.
#[inline]
pub(crate) fn linear_implication(zero_coefficients: bool, positive_constant: bool, same_coefficients: bool, enough_slack: bool) -> bool {
    (zero_coefficients && positive_constant) || (same_coefficients && enough_slack)
}
