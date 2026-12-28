//! Names that the grammar mentions. They have the same numbers in every session, and keywords come first.

use crate::Name;
use crate::lexer::Kind;

macro_rules! words {
    ($($kind:ident $keyword:literal)* ; $($name:ident $text:literal)*) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms, dead_code)]
        #[repr(u32)]
        enum Number { $($kind,)* $($name,)* }
        $(pub const $name: Name = Number::$name as Name;)*
        pub(crate) const WORDS: &[&str] = &[$($keyword,)* $($text,)*];
        pub(crate) const KEYWORDS: &[Kind] = &[$(Kind::$kind,)*];
    };
}

words! {
    KwObject "object" KwImport "import" KwEnum "enum" KwCase "case" KwClass "class" KwDef "def"
    KwPartial "partial" KwMutual "mutual" KwTerminationBy "termination_by" KwDecreasingBy "decreasing_by"
    KwVal "val" KwProperty "property" KwSpec "spec" KwAxiom "axiom" KwMatch "match" KwIf "if" KwElse "else"
    KwBy "by" KwCalc "calc" KwForall "forall" KwExists "exists" KwReturning "returning" KwSorry "sorry"
    KwTrue "true" KwFalse "false" KwProp "Prop" KwType "Type"
    ;
    EMPTY "" WILD "_" STAR "*" DOT "."
    EXPORT "export" PRIVATE "private" MODULE "module" MACHINE "machine" TRAIT "trait" GIVEN "given" FOREIGN "foreign"
    PREFIX "prefix" INFIX "infix" AS "as" TYPE "type" CLOSED "closed" SIZED "sized" OUT "out" IN "in"
    OWN "own" BORROW "borrow" ONCE "once" USING "using" REQUIRES "requires" ENSURES "ensures" RESULT "result"
    STATE "state" INVARIANT "invariant" ACTION "action" COPY "copy" ASSERT "assert"
    AND_WORD "and" OR_WORD "or" NOT_WORD "not"
    DO "do" JOB "job" YIELD "yield" FAIL "fail" VERIFY "verify" USE "use" CLAIM "claim" SPLIT_ON "split_on"
    PARALLEL "parallel" DYNAMIC "dynamic" POOLED "pooled" GROUP "group" MAP "map" CHECKED "checked"
    LIMIT "limit" DIR "dir" ON_COMPLETE "onComplete" TASK "task" EACH "each" THEN "then"
    LOAD "load" SAVE "save" RECEIVE "receive" SEND "send" ARGUMENTS "arguments" LINES "lines"
    AND "And" OR "Or" LEFT "Left" RIGHT "Right" INL "Inl" INR "Inr" INTRO "Intro" UNIT "Unit" MK "Mk" PAIR "Pair"
    BIG_INT "BigInt" HANDLE "handle" STRING "String" LIST "List" REFL "refl" PURE "pure" BIND "bind"
    FLOAT_DECIMAL "floatDecimal" UNIT_PARAM "$unit" GIVEN_MEMBERS "$given" SPLIT_EQ "_splitEq"
    REGION "Region" LOCAL_MEMORY "localMemory" SWAP "swap" SWAP_CELLS "swapCells" READ "Read" WRITE "Write" DONE "Done"
    RESOURCE_ROW "ResourceRow" DYNAMIC_POOL "dynamicPool" PRINT_RESULTS "printTaskResults"
    TASKS_PARALLEL "tasks:parallel" TASKS_ADD "tasks:add" TASKS_CHECKED "tasks:checked" TASKS_JOB "tasks:job"
    PLAN "Plan" EMPTY_PLAN "Empty" TAIL "$tail" EXPAND_TASKS "expandTasks" JOB_TYPE "Job" STOP "Stop"
    YIELD_JOB "yieldJob" TASK_UNIT "$taskUnit" TASK_LOAD "taskLoad" TASK_SAVE "taskSave" TASK_LINES "taskLines"
    RECEIVE_STEP "Receive" SEND_STEP "Send" ARGUMENTS_STEP "Arguments" CLAIM_TYPE "Claim" OUTPUT "Output" INPUT "Input"
    OWN_CLAIM "Own" X "x"
    BIG_UINT "BigUInt" SUCC "Succ" ZERO "Zero" BIG_UINT_LITERAL "bigUIntLiteral" BINARY_DIGITS "BinaryDigits"
    END "End" ODD "Odd" EVEN "Even" NIL "Nil" CONS "Cons" BOOL "Bool" TRUE "True" FALSE "False" EQ "Eq" NOT "Not"
    BIG_INT_MOD "bigIntMod" STR_LEN "strLen" STR_CONCAT "strConcat" STR_CONTAINS "strContains" STR_SLICE "strSlice"
    BIG_INT_TO_STRING "bigIntToString" STR_IS_BIG_INT "strIsBigInt" STR_TO_BIG_INT "strToBigInt"
    STR_INDEX_OF "strIndexOf" STR_REPLACE "strReplace" STR_TRIM "strTrim" STR_CODE_AT "strCodeAt"
    STR_FROM_CODE "strFromCode" STR_STARTS_WITH "strStartsWith"
    OPTION "Option" TREE "Tree" VEC "Vec"
    REFL_CTOR "Refl" EXISTS "Exists" SUBSET "Subset" NOT_BOOL "notBool" AND_BOOL "andBool" OR_BOOL "orBool"
    APPEND "append" PROVE "prove" REFINE "refine" SORRY "$sorry" SORRY_PROP "$sorryProp" EFF "Eff" EFF_ADD "EffAdd"
    PURE_EFFECT "Pure" INT32 "Int32" INT64 "Int64" UINT32 "UInt32" UINT64 "UInt64" FLOAT64 "Float64"
    SYM "sym" TRANS "trans" CONG "cong" ADD "add" SUB "sub" MUL "mul" BEQ "beq" BLE "ble" BLT "blt"
    PLUS "plus" MINUS "minus" TIMES "times" DIV "div" MOD "mod" METHOD "method"
    FLOAT_ADD "floatAdd" FLOAT_SUB "floatSub" FLOAT_MUL "floatMul" FLOAT_DIV "floatDiv" FLOAT_NEGATE "floatNegate"
    FLOAT_EQUALS "floatEquals" FLOAT_AT_MOST "floatAtMost" FLOAT_LESS "floatLess"
    LENGTH "length" TRIM "trim" TO_STRING "toString" CONTAINS "contains" STARTS_WITH "startsWith" INDEX_OF "indexOf"
    SLICE "slice" REPLACE "replace" FILTER "filter" MAP_LIST_ITEMS "mapListItems" FILTER_LIST_ITEMS "filterListItems"
    LT "Lt" EQ_SUBST_LT "eqSubstLt" BIG_UINT_TO_BIG_INT "bigUIntToBigInt" EITHER "Either"
    RUN_CHECKED "runChecked" RUN_GROUP "runGroup" CHECK_CLAIMS "checkClaims" ACCESS_CHECK "AccessCheck" CLEAR "Clear"
    INVALID "Invalid" CONFLICT "Conflict" GROUP_TYPE "Group" ADD_TASK "Add"
    OPAQUE "opaque" GROUND "ground" SIMP "simp" HINT "hint" WF "wf" NOEXTRACT "noextract" DECREASING "decreasing"
    ACC "Acc" BIG_UINT_WF "bigUIntWf" PRELUDE "Prelude"
    BIG_INT_TO_BIG_UINT "bigIntToBigUInt" DIV_BIG_UINT "divBigUInt" MOD_BIG_UINT "modBigUInt" WELL_FOUNDED "WellFounded"
    EXHAUSTIVE "exhaustive" STEP_QUERY "step" REACH "reach" ALWAYS "always"
    IFF "Iff" LE "Le" STEP "Step" HAS_EFF "HasEff" SUB_ROW "SubRow" HERE "Here" IN_LEFT "InLeft" IN_RIGHT "InRight"
    IH "ih" SCRUT "_scrut" MOTIVE_Y "_y" MOTIVE_Q "_q" MOTIVE_F "_f" MOTIVE_D "_d" MOTIVE_P "_p" MOTIVE_S "_s"
    CONDITION "condition" H "h"
    COMM_RING "CommRing" BY_RING "byRing" RING_FORMULA "RingFormula" RING_ATOM "RingAtom"
    RING_ZERO "RingZero" RING_ONE "RingOne" RING_NEGATE "RingNegate" RING_PLUS "RingPlus" RING_TIMES "RingTimes"
    ZERO_FIELD "zero" ONE_FIELD "one" NEGATE "negate"
    ADD_ZERO_RIGHT "addZeroRight" ADD_COMM "addComm" ADD_ASSOC "addAssoc" MUL_ZERO_RIGHT "mulZeroRight"
    MUL_ONE_LEFT "mulOneLeft" MUL_ONE_RIGHT "mulOneRight" MUL_COMM "mulComm" MUL_ASSOC "mulAssoc"
    MUL_DISTRIB_RIGHT "mulDistribRight"
    ZERO_LE "zeroLe" LE_REFL "leRefl" LE_TRANS "leTrans" LE_ANTISYM "leAntisym" LE_ADD_RIGHT "leAddRight"
    LE_ADD_BOTH "leAddBoth" LE_ADD_CANCEL_RIGHT "leAddCancelRight" LE_ADD_INTRO_RIGHT "leAddIntroRight"
    LE_SUCC_ZERO_FALSE "leSuccZeroFalse" LE_SUCC_SELF_FALSE "leSuccSelfFalse" LE_TRANSPORT "leTransport"
    LE_TO_BLE "leToBle" BLE_TO_LE "bleToLe" BLE_FALSE_TO_LE_SUCC "bleFalseToLeSucc"
    LE_SUCC_TO_BLE_FALSE "leSuccToBleFalse" BLT_FALSE_TO_LE "bltFalseToLe" LE_TO_BLT_FALSE "leToBltFalse"
    BEQ_TO_EQ "beqToEq" EQ_TO_BEQ "eqToBeq" BEQ_FALSE_TO_DIFFERS "beqFalseToDiffers" DIFFERS_TO_BEQ_FALSE "differsToBeqFalse"
    BIG_PLUS "bigUIntBigPlus" BIG_TIMES "bigUIntBigTimes" BIG_SUCC "bigUIntBigSucc" BIG_MINUS "bigUIntBigMinus"
    BIG_NON_NEGATIVE "bigUIntBigNonNegative" BIG_LE "bigUIntBigLe" BIG_LE_BACK "bigUIntBigLeBack"
    BIG_NOT_LE "bigUIntBigNotLe" BIG_EQ "bigUIntBigEq" BIG_EQ_BACK "bigUIntBigEqBack" BIG_DIFFERS "bigUIntBigDiffers"
    BIG_LITERAL "bigUIntLiteralToBigInt"
}
