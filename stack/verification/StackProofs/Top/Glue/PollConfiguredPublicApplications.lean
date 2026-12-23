import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage

/-! # Arenas of 1,024 bytes are refused by `InterfaceOf.new` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ConcreteCompileTimeApplications

variable {D : Type} {driver : device.Device D}

/-- With 1,024 bytes in each IP arena, no device can yield a successful
`InterfaceOf.new`. The reassembly arena cannot meet the IPv4 minimum. -/
theorem compile_time_applications_small_arenas_rejected
    (address : Option (Std.Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf 1024#usize 1024#usize) :
    iface.InterfaceOf.new 1024#usize 1024#usize driver address sources ports dev now ≠ ok (some s, dev') := by
  intro made
  obtain ⟨_, _, _, mtu, _, _, limits, _, _, _, _, _, _, _, _, _, _, readLimits, valid, _⟩ :=
    (iface_new_initial_facts driver address sources ports dev dev' now s made).readback
  have divEq (a b q : Usize) (positive : 0 < b.val) (value : a.val / b.val = q.val) :
      a / b = ok q := by
    obtain ⟨got, run, read⟩ := StackDifftest.ok_of_spec (Usize.div_spec (x := a) (y := b) (by scalar_tac))
    rwa [UScalar.eq_of_val_eq (read.trans value)] at run
  have data : fictionet_layer_ip.memory.data_in 1024#usize fictionet_layer_ip.reasm.SLOTS = ok 112#usize := by
    unfold fictionet_layer_ip.memory.data_in fictionet_layer_ip.reasm.SLOTS
      fictionet_layer_ip.reasm.HEAD fictionet_layer_ip.reasm.DATA_MAX
    have subtract : (256#usize - 128#usize : Result Usize) = ok 128#usize := by
      obtain ⟨diff, run, value⟩ := StackDifftest.ok_of_spec
        (Usize.sub_spec (x := 256#usize) (y := 128#usize) (by decide))
      rwa [show diff = 128#usize from UScalar.eq_of_val_eq value.1] at run
    have product : (14#usize * 8#usize : Result Usize) = ok 112#usize := by
      obtain ⟨n, run, value⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 14#usize) (y := 8#usize) (by scalar_tac))
      rwa [show n = 112#usize from UScalar.eq_of_val_eq value] at run
    simp only [show ¬ (4#usize : Usize) = 0#usize by decide, ↓reduceIte,
      divEq 1024#usize 4#usize 256#usize (by decide) rfl, bind_ok,
      show ¬ (256#usize : Usize) ≤ 128#usize by decide, subtract,
      divEq 128#usize 9#usize 14#usize (by decide) rfl, product,
      show ¬ (112#usize : Usize) > 65472#usize by decide]
  have queue : fictionet_layer_ip.icmp.QUEUE = 4#usize := by
    unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS
    rfl
  unfold StackDifftest.configuredIpLimits at readLimits
  rw [queue, divEq 1024#usize 4#usize 256#usize (by decide) rfl, bind_ok, data, bind_ok] at readLimits
  have dataMax : limits.data_max = 112#usize := by
    unfold fictionet_layer_ip.memory.Limits.new at readLimits
    rw [← Result.ok_injective readLimits]
  obtain ⟨_, layout, plusHeader, validFacts⟩ := IpLayerLimitsValid.limits_valid_true.mp valid
  obtain ⟨work, layoutFacts⟩ := IpEffect.layout_to_run _ _ validFacts.layoutCall
  have cap : IpEffect.cappedDataMax limits = 112#usize := by
    unfold IpEffect.cappedDataMax
    rw [dataMax, IpEffect.reasm_DATA_MAX_eq]
    decide
  have eighths : work.eighths = 14#usize := by
    have read := layoutFacts.eighthsCall
    rw [cap, divEq 112#usize 8#usize 14#usize (by decide) rfl] at read
    exact (Result.ok_injective read).symm
  have maxData : layout.data_max = 112#usize := by
    have read := layoutFacts.dataMaxCall
    rw [eighths] at read
    obtain ⟨n, calcRun, value⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 14#usize) (y := 8#usize) (by scalar_tac))
    rw [calcRun] at read
    exact (Result.ok_injective read).symm.trans (UScalar.eq_of_val_eq value)
  have header : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
    rfl
  have sum := validFacts.dataPlusHdrCall
  rw [maxData, header, StackDifftest.usize_add_eq 112#usize 20#usize 132#usize rfl] at sum
  have exactSize : plusHeader = 132#usize := (Result.ok_injective sum).symm
  have bound := validFacts.dataFits
  rw [exactSize] at bound
  have impossible := (Nat.le_max_right mtu.val 576).trans bound
  exact (by decide : ¬ 576 ≤ (132#usize : Usize).val) impossible

end ConcreteCompileTimeApplications

end StackGlue.Poll
