module
public import ZF192Support.Execution.Registers.Commands.AX.Scan

@[expose] public section
namespace ZF192Support.NativeAXSymbolic

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def chunk12 : List Op := (readPlan 21 3870).getD []
theorem rows12 : checkPlan 3870 chunk12 4209 = true := by decide +kernel

end ZF192Support.NativeAXSymbolic
