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
}
