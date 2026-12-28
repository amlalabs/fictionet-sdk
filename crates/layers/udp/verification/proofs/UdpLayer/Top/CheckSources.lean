import UdpLayer.Effect.Source4Of
import UdpLayer.Lemmas.Queue
import UdpLayer.Inv.Sim
import UdpLayer.Top.EachRow

/-! # `Udp::check_sources`

The stack calls it when the host's addresses change. It returns on any table whose send queues read as
queues; it fills a zero IPv4 source from the addresses and rechecks the source of every queued datagram. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `out` is the rows `t` with the sources of each socket from `at_` up to `n` checked. -/
structure UdpRowsChecked (n : Usize) (s4 : U32) (s6 : U128) (ad : AD) (a : UdpEffect.AddressLists)
    (at_ : Usize) (t out : R) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count out = ok n
  before : ∀ i : Usize, i.val < at_.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out i =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i
  empty : ∀ i : Usize, at_.val ≤ i.val → i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok none →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out i = ok none
  row : ∀ (i : Usize) sock es met pay, at_.val ≤ i.val → i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
    ∃ sock' es' met', mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out i = ok (some sock') ∧
      CheckSourceOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
        sock es pay s4 s6 ad a sock' es' met'

variable {mem}

private theorem check_sources_loop_returns
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize} {s4 : U32} {s6 : U128} {ad : AD}
    {a : UdpEffect.AddressLists} (reads : UdpEffect.ReadsAs mem.AddressListInst ad a) :
    ∀ (k : Nat) (at_ : Usize) (t : R), n.val - at_.val = k → at_.val ≤ n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n →
      (∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
        ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) →
      ∃ out, Udp.check_sources_loop mem t s4 s6 ad n at_ = ok out ∧ UdpRowsChecked mem n s4 s6 ad a at_ t out := by
  intro k
  induction k with
  | zero =>
    intro at_ t left le count views
    have stop : ¬ at_ < n := by scalar_tac
    exact ⟨t, by rw [Udp.check_sources_loop.eq_def, ite_eq_right stop],
      ⟨count, fun _ _ => rfl, fun i _ _ => by omega, fun i _ _ _ _ _ _ => by omega⟩⟩
  | succ k ih =>
    intro at_ t left le count views
    have more : at_ < n := by scalar_tac
    obtain ⟨at1, added, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have next : at1.val = at_.val + 1 := by scalar_tac
    obtain ⟨o, back, acc⟩ := laws.law.agree t at_
    rw [Udp.check_sources_loop.eq_def, ite_eq_left more, acc.row_mut, Std.bind_ok]
    cases o with
    | none =>
      obtain ⟨out, rest, after⟩ := ih at1 t (by omega) (by omega) count views
      refine ⟨out, by simp only [uncurry_apply_pair, laws.none_back t at_ back acc.row_mut, added, Std.bind_ok, rest],
        after.count, fun i lt => after.before i (by omega), fun i ge lt was => ?_,
        fun i sock es met pay ge lt was view => ?_⟩ <;> by_cases here : i = at_
      · subst here; exact (after.before i (by omega)).trans was
      · have : i.val ≠ at_.val := fun e => here (UScalar.eq_of_val_eq e)
        exact after.empty i (by omega) lt was
      · subst here; cases Library.ok_inj (acc.row.symm.trans was)
      · have : i.val ≠ at_.val := fun e => here (UScalar.eq_of_val_eq e)
        exact after.row i sock es met pay (by omega) lt was view
    | some sock =>
      obtain ⟨es, met, pay, view⟩ := views at_ sock (by omega) acc.row
      obtain ⟨sock', _, _, checked⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst _
        metas sock view s4 s6 ad a reads
      have wrote := laws.law.write t at_ sock back acc.row_mut sock'
      have self : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) at_ = ok (some sock') :=
        (wrote.rows at_).trans (ite_eq_left rfl)
      have other : ∀ {i : Usize}, i ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) i =
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i :=
        fun {i} ne => (wrote.rows i).trans (ite_eq_right ne)
      obtain ⟨out, rest, after⟩ := ih at1 (back (some sock')) (by omega) (by omega) (wrote.count.trans count)
        (fun i sk lt was => by
          by_cases here : i = at_
          · subst here
            obtain rfl := Option.some.inj (Library.ok_inj (self.symm.trans was))
            exact ⟨_, _, _, checked.view⟩
          · exact views i sk lt ((other here).symm.trans was))
      refine ⟨out, by simp only [uncurry_apply_pair, checked.call, added, Std.bind_ok, rest], after.count,
        fun i lt => ?_, fun i ge lt was => ?_, fun i sk es₁ met₁ pay₁ ge lt was view₁ => ?_⟩
      · exact (after.before i (by omega)).trans (other fun e => by subst e; omega)
      all_goals by_cases here : i = at_
      · subst here; cases Library.ok_inj (acc.row.symm.trans was)
      · have : i.val ≠ at_.val := fun e => here (UScalar.eq_of_val_eq e)
        exact after.empty i (by omega) lt ((other here).trans was)
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (acc.row.symm.trans was))
        obtain ⟨new, es', met', again⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst _
          metas sock view₁ s4 s6 ad a reads
        obtain rfl := Library.ok_inj (checked.call.symm.trans again.call)
        exact ⟨sock', es', met', (after.before i (by omega)).trans self, again⟩
      · have : i.val ≠ at_.val := fun e => here (UScalar.eq_of_val_eq e)
        exact after.row i sk es₁ met₁ pay₁ (by omega) lt ((other here).trans was) view₁

/-- `check_sources` returns, with every socket checked in its place, the IPv4 source filled when it was
zero, and nothing else changed. -/
theorem udp_check_sources
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize}
    {a : UdpEffect.AddressLists} (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (views : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    ∃ rows, Udp.check_sources mem s = ok { s with rows, source4 := UdpEffect.source4Of s.source4 a } ∧
      UdpRowsChecked mem n (UdpEffect.source4Of s.source4 a) s.source6 s.addresses a 0#usize s.rows rows := by
  obtain ⟨rows, run, checked⟩ := check_sources_loop_returns metas laws (s4 := UdpEffect.source4Of s.source4 a)
    (s6 := s.source6) reads n.val 0#usize s.rows (by simp) (by simp) count views
  refine ⟨rows, ?_, checked⟩
  unfold Udp.check_sources
  simp only [UdpEffect.source4_of_eq reads, show fictionet_core.layer.Rows.count _ s.rows = ok n from count, run,
    Std.bind_ok]

variable (mem) in
/-- It leaves the path lesson UDP owes IP as it is. -/
theorem check_sources_keeps_too_big {s s' : Udp X M P R AD} (run : Udp.check_sources mem s = ok s') :
    s'.too_big = s.too_big := by
  unfold Udp.check_sources at run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- Every run of `check_sources` checks the sources of each socket. -/
theorem check_sources_each (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {E : Socket M P → Socket M P → Prop}
    (same_ : ∀ sock, E sock sock) (joins : ∀ {x y z}, E x y → E y z → E x z)
    (edit : ∀ {old new : Socket M P} {s4 s6 ad}, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst old s4 s6 ad = ok new → E old new)
    {s s' : Udp X M P R AD} (run : Udp.check_sources mem s = ok s') :
    ∃ rows source4, s' = { s with rows, source4 } ∧ EachRow mem E s.rows rows := by
  unfold Udp.check_sources at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, checks, run⟩ := Library.bind_ok_inv run
  refine ⟨rows, _, (Library.ok_inj run).symm, .of_loop same_ joins (n := n)
    (loop := fun table at_ => Udp.check_sources_loop mem table _ s.source6 s.addresses n at_)
    (fun table at_ stop => ?_) (fun table at_ after inside run => ?_) _ _ _ _ rfl checks⟩
  · rw [Udp.check_sources_loop, ite_eq_right stop]
  · rw [Udp.check_sources_loop, ite_eq_left inside] at run
    obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
    refine ⟨mid, next, ?_, advance, run⟩
    cases slot with
    | none => cases Library.ok_inj wrote; exact .write laws same_ row .none
    | some old =>
      obtain ⟨_, check, wrote⟩ := Library.bind_ok_inv wrote
      cases Library.ok_inj wrote
      exact .write laws same_ row (.some (edit check))

#print axioms udp_check_sources

end UdpLayerTop
