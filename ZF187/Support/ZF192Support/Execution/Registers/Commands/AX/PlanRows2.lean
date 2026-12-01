module
public import ZF192Support.Execution.Registers.Commands.AX.Scan

@[expose] public section
namespace ZF192Support.NativeAXSymbolic

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def chunk08 : List Op := (readPlan 24 2584).getD []
theorem rows08 : checkPlan 2584 chunk08 2932 = true := by decide +kernel
def chunk09 : List Op := (readPlan 24 2932).getD []
theorem rows09 : checkPlan 2932 chunk09 3248 = true := by decide +kernel
def chunk10 : List Op := (readPlan 24 3248).getD []
theorem rows10 : checkPlan 3248 chunk10 3578 = true := by decide +kernel
def chunk11 : List Op := (readPlan 24 3578).getD []
theorem rows11 : checkPlan 3578 chunk11 3870 = true := by decide +kernel

end ZF192Support.NativeAXSymbolic
