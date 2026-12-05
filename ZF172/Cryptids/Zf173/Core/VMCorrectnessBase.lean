/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.Bootloader
public import Cryptids.Zf173.Core.MachineDef
public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.FrameLayout
public import ZfThirdParty.RegisterProtocol
public import ZfThirdParty.Window
public import ZfThirdParty.Traversal
public import ZfThirdParty.Sites
public import ZfThirdParty.Tree
public import ZfThirdParty.TreeData

/-!
# Concrete `zf_173` Bootstrap Instantiation & Re-Export Hub
(`Cryptids.Zf173.Core.VMCorrectnessBase`)

Re-exports Google's abstract register-machine layer (`Cryptids.Zf173.Core.RMDefs`) and the
7 MIT-adapted contextual DAG VM / `TreeData` / `recordHW` modules (`ZfThirdParty.*`, isolated
under `third_party/jamesyc_busybeaver/`), and defines the concrete blank-tape bootstrap
segments (`recordBoot_*`) connecting the all-blank tape to the canonical VM configuration.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

section RecordInstanceBase

open ZfcIndependentTm.Bootloader

abbrev recordBase : ℤ := -8
def recordInitRho : List Bool := []
abbrev recordInitPad : ℕ := 0

def recordBootLogicalRegs : Fin recordNumRegs → ℕ :=
  fun r => [0, 2, 3, 0, 0, 0, 0, 6, 0].getD r.val 0
def recordBootPhysRegs : Fin recordNumRegs → ℕ :=
  fun r => recordBootLogicalRegs (recordInvPhysReg r)

def recordBootLogicalState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨12, by decide⟩, regs := recordBootLogicalRegs }

def recordBootPhysState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨12, by decide⟩, regs := recordBootPhysRegs }

def recordCanonicalState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨21, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 0, 0, 0].getD r.val 0 }

theorem recordHW_valid : recordHW.checkArithHW recordMachine = true := by decide +kernel

abbrev recordWindowFuel : ℕ := 169

theorem recordInitState_live : recordLive recordBootPhysState.pc = true := by decide +kernel

theorem recordBoot_frame :
    recordBootedZConfig.toConfig =
      (recordHW.frameZConfig recordSitePath recordBase recordInitRho recordBootPhysState.pc
        recordBootPhysState.regs recordInitPad).toConfig :=
  (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)

abbrev recordBootMergeSteps : ℕ := 213

private def recordBootRmCkpt_0 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨19, by decide⟩, regs := fun r => [0, 2, 3, 0, 0, 0, 4, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_1 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2621, by decide⟩, regs := fun r => [1, 3, 3, 0, 0, 0, 5, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_2 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨7, by decide⟩, regs := fun r => [1, 4, 3, 0, 0, 0, 0, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_3 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨34, by decide⟩, regs := fun r => [2, 4, 0, 0, 0, 2, 0, 1, 0].getD r.val 0 }
private def recordBootRmCkpt_4 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2624, by decide⟩, regs := fun r => [2, 2, 0, 0, 0, 5, 0, 0, 1].getD r.val 0 }
private def recordBootRmCkpt_5 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2619, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 1, 0, 0].getD r.val 0 }
private theorem recordBoot_rmSeg_0 :
    ((rmSteps recordLogicalProg 32 recordBootLogicalState).map
      (rmStateEq · recordBootRmCkpt_0)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_1 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_0).map
      (rmStateEq · recordBootRmCkpt_1)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_2 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_1).map
      (rmStateEq · recordBootRmCkpt_2)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_3 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_2).map
      (rmStateEq · recordBootRmCkpt_3)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_4 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_3).map
      (rmStateEq · recordBootRmCkpt_4)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_5 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_4).map
      (rmStateEq · recordBootRmCkpt_5)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_6 :
    ((rmSteps recordLogicalProg 21 recordBootRmCkpt_5).map
      (rmStateEq · recordCanonicalState)).getD false = true := by
  decide +kernel

theorem recordBoot_lift_segments {Q : RMState recordNumRegs recordProgLen → Prop}
    (hstep : ∀ {k : ℕ} {s₁ s₂ : RMState recordNumRegs recordProgLen},
      ((rmSteps recordLogicalProg k s₁).map (rmStateEq · s₂)).getD false = true → Q s₂ → Q s₁)
    (hc : Q recordCanonicalState) :
    Q recordBootLogicalState :=
  hstep recordBoot_rmSeg_0 (hstep recordBoot_rmSeg_1 (hstep recordBoot_rmSeg_2 (hstep recordBoot_rmSeg_3 (hstep recordBoot_rmSeg_4 (hstep recordBoot_rmSeg_5 (hstep recordBoot_rmSeg_6 (hc)))))))

theorem recordBoot_to_canonical :
    RMHalts recordLogicalProg recordBootLogicalState ↔
      RMHalts recordLogicalProg recordCanonicalState :=
  (rmHalts_of_rmStepsEq recordBoot_rmSeg_0).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_1).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_2).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_3).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_4).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_5).trans (rmHalts_of_rmStepsEq recordBoot_rmSeg_6))))))

end RecordInstanceBase

end ZfcIndependentTm.VMCorrectness
