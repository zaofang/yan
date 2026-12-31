"""`tools.llvm_lto` tells a call that a loop makes from one that ends the program."""

from tools.llvm_lto import looped

HEAD = "  10:\tmov    (%rax),%rcx\n"
BACK = "  18:\tjne    10 <yan.0.main+0x4>\n"
CALL = "call   40 <yan_rt_list_at>"


def test_a_call_in_the_loop_is_found() -> None:
    assert looped(f"{HEAD}  14:\t{CALL}\n{BACK}", "yan_rt_list_at") == [CALL]


def test_a_call_after_the_loop_is_not() -> None:
    code = f"{HEAD}  14:\tja     30 <yan.0.main+0x20>\n{BACK}  1c:\tret\n  30:\t{CALL}\n"
    assert looped(code, "yan_rt_list_at") == []
