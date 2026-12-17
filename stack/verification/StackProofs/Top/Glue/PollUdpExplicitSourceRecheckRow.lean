import StackProofs.Top.Glue.PollUdpRetainedSourceHead

/-! # What a native source check and a native pull do to one UDP row

Read back from the native run, for any row and any queue contents:
- `Socket::check_source` keeps the queue's octets and places, and rechecks every
  entry (`QueueRechecked`);
- `Udp::check_sources` does that to every row;
- `Udp::pull` with no SEND error waiting selects a row, and either leaves every
  queue as it was or runs `Udp::unsendable` on the selected head, which checks
  that row again after dropping the head when its source is not held. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitRow

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

abbrev socketCheckSource (mem : memory.Memory UM U P Rows Addr) :=
  Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst

/-- The sender selection `prepare` and `pull` share. -/
abbrev udpSelectSender (mem : memory.Memory UM U P Rows Addr) (s : UdpState) (now : U64) :
    Result (UdpState × Option Usize) :=
  if s.deferred_at = core.num.U64.MAX then do
    let at1 ← Udp.next_sender mem s
    ok (s, at1)
  else do
    let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
    ok (u2, at1)

/-- `Socket::check_source` keeps the queue's octets and rechecks each entry in
its place. -/
theorem socketCheckSource_entries {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {sock sock' : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    {s4 : U32} {s6 : U128} {ad : Addr} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst ad a)
    (run : socketCheckSource mem sock s4 s6 ad = ok sock') :
    ∃ es' met', View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met' pay ∧
      List.Forall₂ (QueueRechecked s4 s6 a) es es' := by
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM s4 s6 ad a reads sock.tx.start sock.tx.len (Slice.len met)
      (by rw [slice_len_val]; exact view.entries) (by rw [slice_len_val]; exact view.room)
      (by rw [slice_len_val]; exact view.start) (by rw [slice_len_val]; exact view.fitsM)
      es view.len.symm sock.tx.len.val 0#usize sock.tx.meta met (by simp) (by scalar_tac) view.hmeta
      (by rw [slice_len_val]) (fun k hk _ => by rw [slice_len_val]; exact view.slots k hk)
  have hex : ∀ k (hk : k < es.length), ∃ m', met'.val[(sock.tx.start.val + k) % met.length]? = some m' ∧
      QueueRechecked s4 s6 a es[k] m' := fun k hk => by
    have := hCheck.after k hk (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have hQueue : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock.tx s4 s6 ad =
      ok { sock.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [view.hmeta, bind_ok, hCheck.call]
  have hTx : sock'.tx = { sock.tx with «meta» := t' } := by
    unfold socketCheckSource Socket.check_source at run
    cases ha : sock.address with
    | none =>
      simp only [ha, UdpEffect.check_eq reads, bind_ok, Std.uncurry_apply_pair, hQueue] at run
      exact (congrArg Socket.tx (Library.ok_inj run)).symm
    | some addr =>
      cases addr <;>
        (simp only [ha, UdpEffect.check_eq reads, bind_ok, Std.uncurry_apply_pair, hQueue] at run
         exact (congrArg Socket.tx (Library.ok_inj run)).symm)
  refine ⟨es', met', ?_, ?_⟩
  · have hLayout : UdpRing.Layout pay.length sock.tx.tail.val (es'.map UdpQueue.run) := by
      have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
        apply List.ext_getElem (by simp [hEsLen])
        intro k hk1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
        have ⟨hR, _⟩ := hgRec k (by simpa [hEsLen] using hk1); unfold UdpQueue.run; rw [hR]
      rw [hRuns]; exact view.layout
    rw [hTx]
    exact ⟨hCheck.metas, view.hpay, hCheck.length ▸ view.entries, (by rw [hEsLen]; exact view.len),
      hCheck.length ▸ view.room, hCheck.length ▸ view.start,
      (fun k hk => by rw [hCheck.length]; simp only [es', List.getElem_ofFn]; exact hgSlot k (hEsLen ▸ hk)),
      hLayout, view.fitsP, hCheck.length ▸ view.fitsM⟩
  · rw [List.forall₂_iff_get]
    refine ⟨hEsLen.symm, fun k hk _ => ?_⟩
    simpa [es'] using hgRec k hk

private theorem check_sources_loop_row {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s4 : U32} {s6 : U128} {ad : Addr} {n slot : Usize} {out : Rows} :
    ∀ (k : Nat) (t : Rows) (i : Usize) (sock : Socket U P), n.val - i.val = k →
      Udp.check_sources_loop mem t s4 s6 ad n i = ok out →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t slot = ok (some sock) →
      (slot.val < i.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out slot = ok (some sock)) ∧
      (i.val ≤ slot.val → slot.val < n.val → ∃ sock', socketCheckSource mem sock s4 s6 ad = ok sock' ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out slot = ok (some sock')) := by
  intro k
  induction k with
  | zero =>
    intro t i sock hk run hRow
    have stop : ¬ i < n := by scalar_tac
    rw [Udp.check_sources_loop, ite_eq_right stop] at run
    obtain rfl := Library.ok_inj run
    exact ⟨fun _ => hRow, fun h1 h2 => absurd h2 (by scalar_tac)⟩
  | succ k ih =>
    intro t i sock hk run hRow
    have inside : i < n := by scalar_tac
    rw [Udp.check_sources_loop, ite_eq_left inside] at run
    obtain ⟨o, back, hRead, hMut⟩ := law.1 t i
    rw [hMut, Std.bind_ok] at run
    obtain ⟨t2, hWrite, hRest⟩ := Library.bind_ok_inv run
    obtain ⟨i1, hAdd, hTail⟩ := Library.bind_ok_inv hRest
    clear run hRest
    have hI1 : i1.val = i.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      exact (congrArg UScalar.val (Library.ok_inj (hAdd.symm.trans hz))).trans hzv
    cases o with
    | none =>
      obtain rfl := Library.ok_inj hWrite
      rw [law.2.2.2 t i back hMut] at hTail
      have hNe : slot ≠ i := by
        rintro rfl; rw [hRead] at hRow; cases Library.ok_inj hRow
      have hNeVal : slot.val ≠ i.val := fun h => hNe (UScalar.eq_of_val_eq h)
      obtain ⟨h1, h2⟩ := ih t i1 sock (by omega) hTail hRow
      exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
    | some old =>
      obtain ⟨new, hCheck, hWrite⟩ := Library.bind_ok_inv hWrite
      obtain rfl := Library.ok_inj hWrite
      have hAfter := (law.2.1 t i old back hMut new).2 slot
      by_cases hSame : slot = i
      · have hOld : old = sock :=
          Option.some.inj (Library.ok_inj (hRead.symm.trans (hSame ▸ hRow)))
        rw [hOld] at hCheck
        rw [ite_eq_left hSame] at hAfter
        obtain ⟨h1, _⟩ := ih _ i1 new (by omega) hTail hAfter
        exact ⟨fun h => absurd h (by rw [hSame]; exact Nat.lt_irrefl _), fun _ _ => ⟨new, hCheck, h1 (by rw [hSame]; omega)⟩⟩
      · have hNeVal : slot.val ≠ i.val := fun h => hSame (UScalar.eq_of_val_eq h)
        rw [ite_eq_right hSame] at hAfter
        obtain ⟨h1, h2⟩ := ih _ i1 sock (by omega) hTail (hAfter.trans hRow)
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩

/-- `Udp::check_sources` checks every socket's sources against the IPv4 source
it first chooses. -/
theorem udpCheckSources_row {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : UdpState} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (run : Udp.check_sources mem s = ok s') {slot : Usize} {sock : Socket U P}
    (hRow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some sock)) :
    s' = { s with rows := s'.rows, source4 := UdpEffect.source4Of s.source4 a } ∧
    ∃ sock', socketCheckSource mem sock (UdpEffect.source4Of s.source4 a) s.source6 s.addresses =
        ok sock' ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows slot = ok (some sock') := by
  unfold Udp.check_sources at run
  rw [UdpEffect.source4_of_eq reads, bind_ok] at run
  obtain ⟨n, hCount, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hLoop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have hLt : slot.val < n.val := by
    by_contra h
    have hNone := law.2.2.1 s.rows n slot hCount (by omega)
    rw [hRow] at hNone; cases Library.ok_inj hNone
  exact ⟨rfl, (check_sources_loop_row law _ s.rows 0#usize sock rfl hLoop hRow).2 (by simp) hLt⟩

/-- `s1` is `s` but for which rows the layer below deferred. -/
structure OnlyDeferrals (mem : memory.Memory UM U P Rows Addr) (s s1 : UdpState) : Prop where
  fields : s1 = { s with rows := s1.rows, deferred_at := s1.deferred_at }
  row : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    ∃ d, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i =
      ok (some { sock with deferred := d })

theorem OnlyDeferrals.refl (mem : memory.Memory UM U P Rows Addr) (s : UdpState) :
    OnlyDeferrals mem s s := ⟨rfl, fun _ sock h => ⟨sock.deferred, h⟩⟩

/-- Selecting the next sender changes at most deferrals. -/
theorem udpSelectSender_rows {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s1 : UdpState} {now : U64} {o : Option Usize}
    (run : udpSelectSender mem s now = ok (s1, o)) : OnlyDeferrals mem s s1 := by
  unfold udpSelectSender at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
    exact .refl mem s
  · obtain ⟨⟨_, s2⟩, hNext, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
    unfold Udp.next_sender_maybe_deferred at hNext
    split at hNext
    · obtain ⟨cleared, hClear, hNext⟩ := Library.bind_ok_inv hNext
      obtain ⟨_, _, hNext⟩ := Library.bind_ok_inv hNext
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hNext)
      unfold Udp.clear_deferred at hClear
      obtain ⟨n, hCount, hClear⟩ := Library.bind_ok_inv hClear
      obtain ⟨rows', hLoop⟩ := clear_deferred_loop_spec mem (udpRowsOkOfLawful law) n n.val 0#usize s.rows
        (by simp) (by simp) hCount
      rw [hLoop.loop, bind_ok] at hClear
      obtain rfl := Library.ok_inj hClear
      refine ⟨rfl, fun i sock hRow => ⟨false, (hLoop.after i (by simp) ?_).2 sock hRow⟩⟩
      by_contra h
      have hNone := law.2.2.1 s.rows n i hCount (by omega)
      rw [hRow] at hNone; cases Library.ok_inj hNone
    · obtain ⟨_, _, hNext⟩ := Library.bind_ok_inv hNext
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hNext)
      exact .refl mem s

private theorem deferred_chosen_rows {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : UdpState} {now : U64} (run : Udp.deferred_chosen mem s now = ok s') :
    ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ d, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i =
        ok (some { sock with deferred := d }) := by
  intro i sock hRow
  unfold Udp.deferred_chosen at run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    obtain ⟨rows', hWrite, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have hRows : s'.rows = rows' := by
      split at run <;> (obtain rfl := Library.ok_inj run; rfl)
    rw [hRows]
    obtain ⟨o', back', hRead, hMut'⟩ := law.1 s.rows s.chosen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut'.symm.trans hMut))
    cases o' with
    | none =>
      obtain rfl := Library.ok_inj hWrite
      rw [law.2.2.2 _ _ _ hMut]
      exact ⟨sock.deferred, hRow⟩
    | some old =>
      obtain rfl := Library.ok_inj hWrite
      rw [(law.2.1 _ _ _ _ hMut _).2 i]
      by_cases hSame : i = s.chosen
      · subst hSame
        obtain rfl := Option.some.inj (Library.ok_inj (hRead.symm.trans hRow))
        exact ⟨true, by rw [ite_eq_left rfl]⟩
      · exact ⟨sock.deferred, by rw [ite_eq_right hSame]; exact hRow⟩
  · obtain rfl := Library.ok_inj run
    exact ⟨sock.deferred, hRow⟩

/-- The row `slot` of `s'` after `Udp::unsendable` on the head of row `slot` of
`s`: `held` keeps the head, otherwise it was dropped; then the socket's sources
were checked again. -/
structure HeadRechecked (mem : memory.Memory UM U P Rows Addr) (a : UdpEffect.AddressLists)
    (s s' : UdpState) (slot : Usize) (es : List Meta) (pay : Slice U8) (held : Bool)
    (sock' : Socket U P) (es' : List Meta) (met' : Slice Meta) : Prop where
  rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows slot = ok (some sock')
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met' pay
  entries : List.Forall₂ (QueueRechecked s.source4 s.source6 a) (if held then es else es.tail) es'

/-- What `Udp::unsendable` on the head of row `at_` does to row `slot`. -/
inductive UnsendableRow (mem : memory.Memory UM U P Rows Addr) (a : UdpEffect.AddressLists)
    (s s' : UdpState) (at_ slot : Usize) (sock : Socket U P) (es : List Meta) (pay : Slice U8) :
    fictionet_core.layer.Pulled Ab → Prop
  /-- The unsendable head is another row's. -/
  | other {ans} (different : at_ ≠ slot) {d : Bool}
      (rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows slot =
        ok (some { sock with deferred := d })) :
      UnsendableRow mem a s s' at_ slot sock es pay ans
  /-- The head waits for an interface address. -/
  | waits (isHead : at_ = slot) {held notLocal : Bool} (verdict : Verdict mem s at_ held true notLocal)
      {d : Bool} (rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows slot =
        ok (some { sock with deferred := d })) :
      UnsendableRow mem a s s' at_ slot sock es pay .Nothing
  /-- The head was kept or dropped, and the row checked again. -/
  | checked (isHead : at_ = slot) {held notLocal : Bool} (verdict : Verdict mem s at_ held false notLocal)
      {sock' : Socket U P} {es' : List Meta} {met' : Slice Meta}
      (row : HeadRechecked mem a s s' slot es pay held sock' es' met') :
      UnsendableRow mem a s s' at_ slot sock es pay (answerOf held notLocal)

/-- `Udp::unsendable` read back on any nonempty row. -/
theorem unsendable_row {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : UdpState} {at_ slot : Usize} {now : U64} {ans : fictionet_core.layer.Pulled Ab}
    {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {a : UdpEffect.AddressLists} (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (hRow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) (nonempty : es ≠ [])
    (run : UnsendableRun mem s at_ now ans s') :
    UnsendableRow mem a s s' at_ slot sock es pay ans := by
  cases run with
  | deferred verdict deferChosen =>
    obtain ⟨d, hAfter⟩ := deferred_chosen_rows law deferChosen slot sock hRow
    by_cases hSame : at_ = slot
    · exact .waits hSame verdict hAfter
    · exact .other hSame hAfter
  | @checked held notLocal s2 t verdict drop recheck =>
    obtain ⟨sock0, hFields, hRow0, hOther, hView0⟩ : ∃ sock0 : Socket U P,
        (s2.source4 = s.source4 ∧ s2.source6 = s.source6 ∧ s2.addresses = s.addresses) ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows slot = ok (some sock0) ∧
        (at_ ≠ slot → sock0 = sock) ∧
        (at_ = slot → View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock0.tx (if held then es else es.tail) met pay) := by
      cases drop with
      | kept => exact ⟨sock, ⟨rfl, rfl, rfl⟩, hRow, fun _ => rfl, fun _ => view⟩
      | dropped refuse =>
        obtain ⟨o, back, hRead, hMut⟩ := law.1 s.rows at_
        by_cases hSame : at_ = slot
        · subst hSame
          obtain rfl := Library.ok_inj (hRead.symm.trans hRow)
          obtain ⟨hd, tl, rfl⟩ := List.exists_cons_of_ne_nil nonempty
          obtain ⟨q', hPop, hView'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
          obtain rfl := Library.ok_inj ((refuse_spec mem s at_ sock back hMut q' hPop).symm.trans refuse)
          exact ⟨{ sock with tx := q', wait_v6 := .None }, ⟨rfl, rfl, rfl⟩,
            by rw [(law.2.1 _ _ _ _ hMut _).2 at_, ite_eq_left rfl], fun h => (h rfl).elim, fun _ => hView'⟩
        · unfold Udp.refuse at refuse
          rw [hMut, bind_ok] at refuse
          cases o with
          | none =>
            obtain rfl := Library.ok_inj refuse
            exact ⟨sock, ⟨rfl, rfl, rfl⟩, by rw [law.2.2.2 _ _ _ hMut]; exact hRow,
              fun _ => rfl, fun h => (hSame h).elim⟩
          | some old =>
            obtain ⟨q', _, refuse⟩ := Library.bind_ok_inv refuse
            obtain rfl := Library.ok_inj refuse
            exact ⟨sock, ⟨rfl, rfl, rfl⟩,
              by rw [(law.2.1 _ _ _ _ hMut _).2 slot, ite_eq_right (Ne.symm hSame)]; exact hRow,
              fun _ => rfl, fun h => (hSame h).elim⟩
    obtain ⟨o, back, hRead, hMut⟩ := law.1 s2.rows at_
    by_cases hSame : at_ = slot
    · subst hSame
      obtain rfl := Library.ok_inj (hRead.symm.trans hRow0)
      cases recheck with
      | none row => cases (Prod.mk.inj (Library.ok_inj (hMut.symm.trans row))).1
      | some row check =>
        obtain ⟨hSk, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut.symm.trans row))
        obtain rfl := Option.some.inj hSk
        rw [hFields.1, hFields.2.1, hFields.2.2] at check
        obtain ⟨es', met', hView', hEntries⟩ := socketCheckSource_entries hM (hView0 rfl) reads check
        exact .checked rfl verdict
          ⟨by dsimp only; rw [(law.2.1 _ _ _ _ hMut _).2 at_, ite_eq_left rfl], hView', hEntries⟩
    · obtain rfl := hOther hSame
      refine .other hSame (d := sock0.deferred) ?_
      cases recheck with
      | none row => dsimp only; rw [law.2.2.2 _ _ _ row]; exact hRow0
      | some row _ =>
        dsimp only
        rw [(law.2.1 _ _ _ _ row _).2 slot, ite_eq_right (Ne.symm hSame)]; exact hRow0

/-- `Udp::pull` with no SEND error waiting: it selects a sender, then leaves the
selected head alone, sendable as it stands, or runs `Udp::unsendable` on it. -/
theorem udpPull_idle_cases {mem : memory.Memory UM U P Rows Addr}
    {s s' : UdpState} {now : U64} {ans : fictionet_core.layer.Pulled Ab}
    (idle : s.send_error = none) (run : udpPull mem s now = ok (ans, s')) :
    ∃ s1 o, udpSelectSender mem s now = ok (s1, o) ∧
      ((ans = .Nothing ∧ s' = s1 ∧ ∀ at_ m, o = some at_ → Udp.first mem s1 at_ = ok (some m) →
          unspecified_source mem m s1.bootstrap = ok false → Udp.sendable mem s1 m = ok true) ∨
       ∃ at_ m, o = some at_ ∧ Udp.first mem s1 at_ = ok (some m) ∧
          (unspecified_source mem m s1.bootstrap = ok false → Udp.sendable mem s1 m = ok false) ∧
          UnsendableRun mem s1 at_ now ans s') := by
  simp only [udpPull,
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
    idle] at run
  obtain ⟨⟨s1, o⟩, hSelect, run⟩ := Library.bind_ok_inv run
  refine ⟨s1, o, hSelect, ?_⟩
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact Or.inl ⟨rfl, rfl, fun _ _ h => by cases h⟩
  | some at_ =>
    obtain ⟨first, hFirst, run⟩ := Library.bind_ok_inv run
    cases first with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine Or.inl ⟨rfl, rfl, fun at' m h hm => ?_⟩
      obtain rfl := Option.some.inj h
      rw [hFirst] at hm; cases Library.ok_inj hm
    | some m =>
      obtain ⟨b, hUnspec, run⟩ := Library.bind_ok_inv run
      obtain ⟨b1, hSendable, run⟩ := Library.bind_ok_inv run
      have hOwn : unspecified_source mem m s1.bootstrap = ok false → Udp.sendable mem s1 m = ok b1 := by
        intro hFalse
        obtain rfl := Library.ok_inj (hUnspec.symm.trans hFalse)
        simpa using hSendable
      cases b1 with
      | true =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        refine Or.inl ⟨rfl, rfl, fun at' m' h hm hFalse => ?_⟩
        obtain rfl := Option.some.inj h
        obtain rfl := Option.some.inj (Library.ok_inj (hFirst.symm.trans hm))
        exact hOwn hFalse
      | false =>
        exact Or.inr ⟨at_, m, rfl, hFirst, hOwn, (unsendable_effect mem _ _ _ _ _).mp run⟩

end ExplicitRow

#print axioms socketCheckSource_entries
#print axioms udpCheckSources_row
#print axioms udpSelectSender_rows
#print axioms unsendable_row
#print axioms udpPull_idle_cases

end StackGlue.Poll
