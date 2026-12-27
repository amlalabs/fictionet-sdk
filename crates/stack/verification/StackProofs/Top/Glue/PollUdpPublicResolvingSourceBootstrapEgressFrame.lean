import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressPlain

/-! # The records across row choice -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst
variable {mem : memory.Memory UM U P Rows Addr}

/-- A row kept but for its deferral mark. -/
theorem udpRowsSettled_of_kept (laws : RowsLawful (uRowsBr mem)) {n : Usize} {before after : Rows}
    (count : (uRowsBr mem).count before = ok n) (count' : (uRowsBr mem).count after = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem before after i) :
    UdpRowsSettled mem before after ∧ ∀ i old new, (uRowsBr mem).row before i = ok (some old) →
      (uRowsBr mem).row after i = ok (some new) → ∃ d, new = { old with deferred := d } := by
  have inside : ∀ {i old}, (uRowsBr mem).row before i = ok (some old) → i.val < n.val := by
    intro i old read
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.2.2.1 _ _ _ count (Nat.le_of_not_lt past)))
  refine ⟨⟨count'.trans count.symm, fun i h => ?_, fun i old h => ?_⟩, fun i old new h h' => ?_⟩
  · by_cases lt : i.val < n.val
    · exact (rows i lt).1 h
    · exact laws.2.2.1 _ _ _ count' (Nat.le_of_not_lt lt)
  · obtain ⟨d, now⟩ := (rows i (inside h)).2 old h
    exact ⟨_, now, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩
  · obtain ⟨d, now⟩ := (rows i (inside h)).2 old h
    exact ⟨d, (Option.some.inj (Library.ok_inj (now.symm.trans h'))).symm⟩

/-- Row choice: every record and its phase stay. -/
theorem bootstrapUdp_selected (laws : RowsLawful (uRowsBr mem)) {n : Usize} {u u' : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    (frame : UdpPullFrame u u') (count : (uRowsBr mem).count u'.rows = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' ∧
      ∀ t : BootstrapUdpTracked, ∀ phase, t.InPhase mem u' phase ↔ t.InPhase mem u phase := by
  obtain ⟨kept, same_⟩ := udpRowsSettled_of_kept laws table.count count rows
  have boot : u'.bootstrap = u.bootstrap := by unfold UdpPullFrame at frame; rw [frame]
  refine ⟨table.settled laws kept boot, plain.settled laws table.views kept boot fun i old new was now some_ => ?_,
    fun t phase => BootstrapUdpTracked.phase_same (fun i => ⟨?_, ?_⟩) phase⟩
  · obtain ⟨d, rfl⟩ := same_ i old new was now
    exact .inl some_
  · rintro ⟨new, now, port, held⟩
    obtain ⟨old, was, s⟩ := kept.back laws now
    exact ⟨old, was, s.settings.1.symm.trans port, s.settings.2.2.2.symm.trans held⟩
  · rintro ⟨old, was, port, held⟩
    obtain ⟨new, now, s⟩ := kept.row i old was
    exact ⟨new, now, s.settings.1.trans port, s.settings.2.2.2.trans held⟩

end StackGlue.Poll
