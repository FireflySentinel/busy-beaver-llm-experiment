module
public import ZF185.Machine.Startup
public import ZF185.Machine.FrameLayout
public import ZF185.Machine.Startup.Initial

@[expose] public section
namespace M185.Startup
open BinaryTape M185.Calibration

set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

/-- The padding outside the fixed 38-cell program window. -/
def startupPadding : Nat := 109

/-- The 13 cells to the right of the guard endpoint at the blank-run checkpoint. -/
def rightTail : List Bool :=
  [true, false, false, false, true, false, false, true, true, true, true, true, true]

theorem final_exact : unpack checkpoint8 = frameN sourceStart.pc sourceStart.registers startupPadding rightTail := by
  decide +kernel

theorem blank_to_frame :
    Reach literal (zc 0 [] []) (frameN sourceStart.pc sourceStart.registers startupPadding rightTail) :=
  ⟨67158, by simpa only [final_exact] using startup_exact⟩

end M185.Startup
