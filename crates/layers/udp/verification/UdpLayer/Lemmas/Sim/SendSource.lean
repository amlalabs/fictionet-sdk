import AddressOctets
import UdpLayer.Effect.Resolved
import UdpLayer.Effect.SourceOk
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Lemmas.Memory
import CoreProofs.Effect.Addresses.V4
import CoreProofs.Effect.Addresses.V6

/-! # Send: the source and the queue

`choose_source_spec` states `Udp::choose_source`; `queue_anywhere_loop_spec`:
the loop pushes the send onto the first row with room, or changes no row. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem perm_flatMap_set {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (hk : k < n) :
    ((List.range n).flatMap (fun i => if i = k then g i ++ [x] else g i)).Perm
      ((List.range n).flatMap g ++ [x]) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    by_cases e : k = m
    · subst e
      have hpre : (List.range k).flatMap (fun i => if i = k then g i ++ [x] else g i) =
          (List.range k).flatMap g := by
        apply List.flatMap_congr
        intro i hi
        rw [List.mem_range] at hi
        simp [show i ≠ k by omega]
      rw [hpre]
      simp [List.append_assoc]
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => e h.symm
      simp only [hne, ↓reduceIte]
      have h1 := (ih hlt).append_right (g m)
      have h2 : List.Perm (((List.range m).flatMap g ++ [x]) ++ g m)
          (((List.range m).flatMap g ++ g m) ++ [x]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm)
      exact h1.trans h2

/-- The entries of a queue stand for the sends they stood for once their runs
are moved with their octets, and one more behind them for its own. -/
theorem sends_moved {c : Cfg} {pay pay' : List U8} {gap : Nat} {es : List Meta} {g : List Udp.Host.Taken}
    {m : Meta} {t : Udp.Host.Taken} (sends : List.Forall₂ (SendOf c pay) es g)
    (keeps : ∀ e ∈ es, octetsOf pay' (moved gap e) = octetsOf pay e) (last : SendOf c pay' m t) :
    List.Forall₂ (SendOf c pay') (es.map (moved gap) ++ [m]) (g ++ [t]) := by
  induction sends with
  | nil => exact .cons last .nil
  | cons h _ ih =>
    refine .cons ?_ (ih fun e he => keeps e (List.mem_cons_of_mem _ he))
    obtain ⟨parts, outbound⟩ := h.outbound
    exact { h with
      outbound := ⟨parts, { outbound with
        source := outbound.source.imp (fun s => { s with })
          (.imp (fun s => { s with }) fun s => { s with boot := { s.boot with } }) }⟩
      data := by rw [keeps _ List.mem_cons_self]; exact h.data }

/-- A send queue `tx` reads as `es`, `met`, `pay` and cannot take `data`: it
holds an entry or its payload is shorter than `data`. -/
structure TxFull (tx : Queue M P) (data : Slice U8) (es : List Meta) (met : Slice Meta) (pay : Slice U8) :
    Prop where
  /-- The queue reads as `es`, `met`, `pay`. -/
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay
  /-- It holds an entry or is too short. -/
  full : es ≠ [] ∨ pay.length < data.length

/-- `data` was queued from `at'` on at row `j` of `t`, its socket `s0` and the
queue `q'` after the push, the rows `t'` holding `s0` with `q'` there. -/
structure QueuedAt (dst loc : fictionet_core.addresses.Address) (dport : U16) (e : Entry)
    (data : Slice U8) (n at' : Usize) (t t' : R) (j : Usize) (s0 : Socket M P) (q' : Queue M P) : Prop where
  /-- The row is from `at'` on. -/
  ge : at'.val ≤ j.val
  /-- The row is one of the first `n`. -/
  lt : j.val < n.val
  /-- It holds `s0`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s0)
  /-- The push onto its send queue. -/
  push : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0.tx loc dst dport e data = ok (true, q')
  /-- The rows after. -/
  rows : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = if i = j then ok (some { s0 with tx := q' }) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i

/-- What `Udp.queue_anywhere_loop` from `at'` answers (`b`, `t'`): the loop
answers them with the same count, and either `data` was queued at one row, or
the rows are unchanged and every send queue from `at'` on is full. -/
structure QueueAnywhereOut (dst loc : fictionet_core.addresses.Address) (dport : U16) (e : Entry)
    (data : Slice U8) (n at' : Usize) (t t' : R) (b : Bool) : Prop where
  /-- The loop answers `b` and `t'`. -/
  loop : Udp.queue_anywhere_loop mem t loc dst dport e data n at' = ok (b, t')
  /-- The row count. -/
  row_count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok n
  /-- Queued at one row, or every queue from `at'` on full. -/
  queued : match b with
    | true => ∃ j s0 q', QueuedAt mem dst loc dport e data n at' t t' j s0 q'
    | false =>
      (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i) ∧
      (∀ i s, at'.val ≤ i.val → i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s) →
        ∃ es met pay, TxFull mem s.tx data es met pay)

/-- `queue_anywhere_loop` pushes the send onto the first row with room and returns `true`,
or returns `false` leaving every row unchanged when every populated row's send
queue either already holds an entry or has payload buffer shorter than `data`. -/
theorem queue_anywhere_loop_spec
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (dst loc : fictionet_core.addresses.Address) (dport : U16) (e : Entry)
    (data : Slice U8) (n : Usize) :
    ∀ (k : Nat) (at' : Usize) (t : R), n.val - at'.val = k → at'.val ≤ n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n →
      (∀ i s, at'.val ≤ i.val → i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s) →
        ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst s.tx es met pay) →
      ∃ t' b, QueueAnywhereOut mem dst loc dport e data n at' t t' b := by
  intro k
  induction k with
  | zero =>
    intro at' t hk hle hcnt _
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨t, false, { loop := (by rw [Udp.queue_anywhere_loop]; simp [hlt]), row_count := hcnt, queued := ⟨fun _ => rfl, fun i _ hi1 hi2 _ => by omega⟩ }⟩
  | succ k ih =>
    intro at' t hk hle hcnt hviews
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, back, hrowAt⟩ := hRows.law.agree t at'
    have hro := hrowAt.row
    have hrm := hrowAt.row_mut
    rcases o with _ | s0
    · have hback := hRows.none_back t at' back hrm
      obtain ⟨t', b, hqa'⟩ :=
        ih at1 t (by omega) (by omega) hcnt
          (fun i s hi1 hi2 hs => hviews i s (by omega) hi2 hs)
      have hloop := hqa'.loop
      have hbm := hqa'.queued
      refine ⟨t', b, { hqa' with loop := (by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hat1, hback, hloop]), queued := ?_ }⟩
      cases b with
      | true =>
        obtain ⟨j', s0', q', hqat'⟩ := hbm
        have hj'1 := hqat'.ge
        exact ⟨j', s0', q', { hqat' with ge := (by omega) }⟩
      | false =>
        obtain ⟨hsame', hfull'⟩ := hbm
        refine ⟨hsame', fun i s hi1 hi2 hs => ?_⟩
        by_cases e : i = at'
        · subst e; rw [hro] at hs; simp at hs
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          exact hfull' i s (by omega) hi2 hs
    · obtain ⟨es, met, pay, hv⟩ := hviews at' s0 (le_refl _) hltv hro
      obtain ⟨b, q', hpo⟩ := push_tx_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP hv loc dst dport e data
      have hpush := hpo.call
      have hfalse := hpo.full
      have htrue := hpo.queued
      cases b
      · obtain ⟨rfl, hfull0⟩ := hfalse rfl
        have hwrit := hRows.law.write t at' s0 back hrm s0
        have hcnt1 := hwrit.count
        have hrow1 := hwrit.rows
        have hsame : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s0)) i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i := by
          intro i; rw [hrow1]; by_cases e : i = at' <;> simp [e, hro]
        obtain ⟨t', b', hqa⟩ :=
          ih at1 (back (some s0)) (by omega) (by omega) (by rw [hcnt1, hcnt])
            (fun i s hi1 hi2 hs => by rw [hsame] at hs; exact hviews i s (by omega) hi2 hs)
        have hloop := hqa.loop
        have hbm := hqa.queued
        refine ⟨t', b', { hqa with loop := (by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hpush, hat1, hloop]), queued := ?_ }⟩
        cases b' with
        | true =>
          obtain ⟨j', s0', q'', hqat⟩ := hbm
          have hj'1 := hqat.ge
          have hj'r := hqat.row
          have hrows' := hqat.rows
          exact ⟨j', s0', q'', { hqat with ge := (by omega), row := (by rw [← hsame]; exact hj'r), rows := (fun i => by rw [hrows', hsame]) }⟩
        | false =>
          obtain ⟨hsame', hfull'⟩ := hbm
          refine ⟨fun i => by rw [hsame', hsame], fun i s hi1 hi2 hs => ?_⟩
          by_cases e : i = at'
          · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact ⟨es, met, pay, { view := hv, full := hfull0 }⟩
          · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
            exact hfull' i s (by omega) hi2 (by rw [hsame]; exact hs)
      · have hwrit := hRows.law.write t at' s0 back hrm { s0 with tx := q' }
        have hcnt1 := hwrit.count
        have hrow1 := hwrit.rows
        refine ⟨back (some { s0 with tx := q' }), true,
          { loop := by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hpush]
            row_count := by rw [hcnt1, hcnt]
            queued := ⟨at', s0, q', { ge := le_refl _, lt := hltv, row := hro, push := hpush, rows := hrow1 }⟩ }⟩

theorem u32_zero_to_be_bytes :
    octs (core.num.U32.to_be_bytes 0#u32).val = [0, 0, 0, 0] := by
  have h : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  simp [h]

private theorem u32_max_to_be_bytes :
    octs (core.num.U32.to_be_bytes core.num.U32.MAX).val = [255, 255, 255, 255] := by
  have h : (core.num.U32.to_be_bytes core.num.U32.MAX).val = [255#u8, 255#u8, 255#u8, 255#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  simp [h]

theorem v4_eq_zero_iff (a : Std.Array U8 4#usize) :
    core.num.U32.from_be_bytes a = 0#u32 ↔ toAddress (.V4 a) = .v4 [0, 0, 0, 0] rfl := by
  constructor
  · intro h
    have ha : a = core.num.U32.to_be_bytes 0#u32 := by rw [← h, AddressOctets.u32_to_from]
    subst ha
    simp only [toAddress, Udp.Host.Address.v4.injEq]
    exact u32_zero_to_be_bytes
  · intro h
    simp only [toAddress, Udp.Host.Address.v4.injEq] at h
    have ha : a = core.num.U32.to_be_bytes 0#u32 := by
      apply Std.Array.ext
      apply octs_inj
      rw [h, u32_zero_to_be_bytes]
    rw [ha, from_to_u32]

theorem choose_source_spec
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6) (hA : UdpEffect.ReadsAs mem.AddressListInst s.addresses c.addrs)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
    (st : Udp.Host.State) (busy : Bool)
    (hnb : ∀ a, req.source = some a →
      Udp.Host.InitializationSend (sendFactsOf c st.ports st.bootstrap (sendOf req)) (toAddress a)
        (toAddress req.destination) = false) :
    ∃ r, Udp.choose_source mem s
        req.source req.destination = ok r ∧
      match r with
      | .Ok loc =>
          Udp.Host.sendSource (sendFactsOf c st.ports st.bootstrap (sendOf req)) (sendOf req) =
            some (toAddress loc) ∧
          (source_ok loc req.destination c.s4 c.s6 = ok true ∨
            OtherAddr c.addrs loc req.destination) ∧
          resolved loc c.s4 c.s6 = ok loc
      | .Err why =>
          Udp.Host.RefusalAllowed
            { sendFactsOf c st.ports st.bootstrap (sendOf req) with sendQueueBusy := busy }
            (sendOf req) (udpSendRefusalOf why) := by
  cases hsrc : req.source with
  | none =>
    cases hdst : req.destination with
    | V4 d =>
      obtain ⟨g, hg, -⟩ := group4_spec c.s4
      by_cases hc4 : c.s4 = 0#u32
      · refine ⟨.Err .NoSourceAddress,
          by unfold Udp.choose_source; rw [hs4, hg]; simp [hc4], ?_⟩
        exact ⟨by simp [sendOf, hsrc], by simp [sendFactsOf, sendOf, hdst, toAddress,
          Udp.Host.Address.isV4, hc4]⟩
      · have hg0 := hcfg.s4_not_group hc4
        refine ⟨.Ok (.V4 (core.num.U32.to_be_bytes c.s4)),
          by unfold Udp.choose_source; simp [CoreEffect.Addresses.v4_eq, hs4, hg0, hc4],
          ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · simp [Udp.Host.sendSource, sendFactsOf, sendOf, hsrc, hdst, toAddress,
            Udp.Host.Address.isV4, hc4]
        · obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v4 _ d c.s4 c.s6
          exact Or.inl (run.trans (congrArg ok (passes.2 ⟨hc4, hg0, Or.inr (from_to_u32 _)⟩)))
        · exact UdpEffect.resolved_specified4 _ _ (by rw [from_to_u32]; exact hc4)
    | V6 d =>
      obtain ⟨g, hg, -⟩ := group6_spec c.s6
      by_cases hc6 : c.s6 = 0#u128
      · refine ⟨.Err .NoSourceAddress,
          by unfold Udp.choose_source; rw [hs6, hg]; simp [hc6], ?_⟩
        exact ⟨by simp [sendOf, hsrc], by simp [sendFactsOf, sendOf, hdst, toAddress,
          Udp.Host.Address.isV4, hc6]⟩
      · have hg0 := hcfg.s6_not_group hc6
        refine ⟨.Ok (.V6 (core.num.U128.to_be_bytes c.s6)),
          by unfold Udp.choose_source; simp [CoreEffect.Addresses.v6_eq, hs6, hg0, hc6],
          ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · simp [Udp.Host.sendSource, sendFactsOf, sendOf, hsrc, hdst, toAddress,
            Udp.Host.Address.isV4, hc6]
        · obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v6 _ d c.s4 c.s6
          exact Or.inl (run.trans (congrArg ok (passes.2 ⟨hc6, hg0, Or.inr (from_to_u128 _)⟩)))
        · exact UdpEffect.resolved_specified6 _ _ (by rw [from_to_u128]; exact hc6)
  | some a =>
    obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) mem hcfg hs4 hs6 hA a
    cases bown
    · refine ⟨.Err .SourceNotLocal, by unfold Udp.choose_source; simp [hown], ?_⟩
      refine ⟨toAddress a, by simp [sendOf, hsrc], ?_⟩
      rintro (⟨hmem, -⟩ | hinit)
      · have := hownv.2 hmem; cases this
      · have h2 : Udp.Host.InitializationSend
            { sendFactsOf c st.ports st.bootstrap (sendOf req) with sendQueueBusy := busy }
            (toAddress a) (sendOf req).destination = false := hnb a hsrc
        rw [h2] at hinit; cases hinit
    · have hmem : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
      have hsf := UdpEffect.same_family_spec a req.destination
      cases hsfv : (toAddress a).sameFamily (toAddress req.destination)
      · rw [hsfv] at hsf
        refine ⟨.Err .FamilyMismatch, by unfold Udp.choose_source; simp [hown, hsf], ?_⟩
        exact ⟨toAddress a, by simp [Udp.Host.sendSource, sendOf, hsrc], hsfv⟩
      · rw [hsfv] at hsf
        refine ⟨.Ok a, by unfold Udp.choose_source; simp [hown, hsf], ?_⟩
        refine ⟨by simp [Udp.Host.sendSource, sendOf, hsrc], ?_, ?_⟩
        · cases a with
          | V4 o =>
            cases hdst : req.destination with
            | V6 _ => simp [toAddress, Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hdst] at hsfv
            | V4 _ =>
              rcases (mem_hostAddressesOf_v4_unicast hcfg o).1 hmem with ⟨hc4, hu⟩ | hoth
              · left
                have hg0 := hcfg.s4_not_group hc4
                obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v4 o _ c.s4 c.s6
                rw [run, passes.2 ⟨hc4, hg0, Or.inr hu⟩]
              · right; exact hoth
          | V6 o =>
            cases hdst : req.destination with
            | V4 _ => simp [toAddress, Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hdst] at hsfv
            | V6 _ =>
              rcases (mem_hostAddressesOf_v6_unicast hcfg o).1 hmem with ⟨hc6, hu⟩ | hoth
              · left
                have hg0 := hcfg.s6_not_group hc6
                obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v6 o _ c.s4 c.s6
                rw [run, passes.2 ⟨hc6, hg0, Or.inr hu⟩]
              · right; exact hoth
        · cases a with
          | V4 o =>
            have h0 : core.num.U32.from_be_bytes o ≠ 0#u32 := by
              rcases (mem_hostAddressesOf_v4 c o).1 hmem with ⟨hc4, hu⟩ | ⟨h0, -⟩
              · rw [hu]; exact hc4
              · exact h0
            exact UdpEffect.resolved_specified4 _ _ h0
          | V6 o =>
            have h0 : core.num.U128.from_be_bytes o ≠ 0#u128 := by
              rcases (mem_hostAddressesOf_v6 c o).1 hmem with ⟨hc6, hu⟩ | ⟨h0, -⟩
              · rw [hu]; exact hc6
              · exact h0
            exact UdpEffect.resolved_specified6 _ _ h0

/-- A checked source `loc` of a send to `dst`: the pseudo-header addresses `A`,
one of the host's addresses, not a group address and not zero. -/
structure SourceFacts (c : Cfg) (loc dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs) : Prop where
  /-- The pseudo-header addresses. -/
  same_ip : SameIp loc dst A
  /-- One of the host's addresses. -/
  host : toAddress loc ∈ hostAddressesOf c
  /-- Not a group address. -/
  not_group : (toAddress loc).groupAddress = false
  /-- Not zero. -/
  not_zero : (toAddress loc).zero = false

/-- A source `sendable` accepts (the interface's, `source_ok`, or another of
the host's addresses, `OtherAddr`), as `resolved` leaves it: of the remote's
family, one of the host's addresses, not a group address, not zero. -/
theorem src_facts {c : Cfg}
    {loc dst : fictionet_core.addresses.Address}
    (hsrc : source_ok loc dst c.s4 c.s6 = ok true ∨ OtherAddr c.addrs loc dst)
    (hres : resolved loc c.s4 c.s6 = ok loc) :
    ∃ A, SourceFacts c loc dst A := by
  rcases hsrc with hsok | hoth
  · obtain ⟨⟨A, hA⟩, hnum, hgrp, hzero⟩ := source_facts loc dst c.s4 c.s6 hsok loc hres
    refine ⟨A, { same_ip := hA, host := ?_, not_group := hgrp, not_zero := hzero }⟩
    cases hml : loc with
    | V4 u =>
      rw [hml] at hnum; obtain ⟨hu, hs40⟩ := hnum
      exact (mem_hostAddressesOf_v4 c u).2 (Or.inl ⟨hs40, hu⟩)
    | V6 u =>
      rw [hml] at hnum; obtain ⟨hu, hs60⟩ := hnum
      exact (mem_hostAddressesOf_v6 c u).2 (Or.inl ⟨hs60, hu⟩)
  · have hof := other_facts loc dst c.s4 c.s6 c.addrs hoth loc hres
    obtain ⟨A, hA⟩ := hof.same_ip
    have hmem := hof.held
    have hgrp := hof.not_group
    have hzero := hof.not_zero
    refine ⟨A, { same_ip := hA, host := ?_, not_group := hgrp, not_zero := hzero }⟩
    cases loc with
    | V4 u => exact (mem_hostAddressesOf_v4 c u).2 (Or.inr hmem)
    | V6 u => exact (mem_hostAddressesOf_v6 c u).2 (Or.inr hmem)

/-- A send from `src` (the address `a`) to `dst` port `port` under the
bootstrap permission: `bootSendOf` allows it, and row `j` of `t`, one of the
first `n`, holds the socket `sj` bound to that port and holding the
permission the configuration acquires. -/
structure AcquiringSender (c : Cfg) (t : R) (n : Usize) (src : Option fictionet_core.addresses.Address)
    (port : U16) (dst : fictionet_core.addresses.Address) (j : Usize) (a : fictionet_core.addresses.Address)
    (sj : Socket M P) : Prop where
  /-- The send is from `a`. -/
  src : src = some a
  /-- `bootSendOf` allows it. -/
  boot_send : bootSendOf .Acquiring a dst = true
  /-- The row is one of the first `n`. -/
  lt : j.val < n.val
  /-- It holds `sj`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some sj)
  /-- Bound to the send's port. -/
  port_eq : sj.port = port
  /-- A bound port. -/
  port_ne : port ≠ 0#u16
  /-- `sj` holds the permission. -/
  acquiring : sj.bootstrap = .Acquiring
  /-- The configuration acquires it. -/
  boot : c.boot = .Acquiring

variable {mem} in
/-- What `acquiring_of` answers: the socket that holds the bootstrap
permission for a send from 0.0.0.0 to 255.255.255.255 from its port, or none
when no port of the host holding the permission is the send's source port. -/
theorem acquiring_of_spec
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n)
    (src : Option fictionet_core.addresses.Address) (port : U16)
    (dst : fictionet_core.addresses.Address) :
    ∃ r, Udp.acquiring_of mem
        s src port dst = ok r ∧
      (r = none → ∀ a, src = some a → bootSendOf .Acquiring a dst = true →
        q.host.bootstrap.any (fun p => p.port == port.val) = false) ∧
      (∀ j, r = some j → ∃ a sj, AcquiringSender mem c s.rows n src port dst j a sj) := by
  have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i
    have h := hrowAt.row
    exact ⟨o, h⟩
  cases hsrc : src with
  | none => exact ⟨none, by unfold Udp.acquiring_of; simp, (fun _ a h => by cases h), (fun j h => by cases h)⟩
  | some a =>
    cases hbs : bootSendOf .Acquiring a dst
    · refine ⟨none, ?_, fun _ a' ha' hb => ?_, fun j h => by cases h⟩
      · unfold Udp.acquiring_of Udp.acquiring_sender; simp [bootstrap_send_eq, hbs]
      · simp only [Option.some.injEq] at ha'; subst ha'; rw [hbs] at hb; cases hb
    · obtain ⟨r, hr, hans⟩ := find_acquiring_spec mem c.boot s hs.bootstrapMode port n
        hs.count hrow
      have hfa : Udp.acquiring_of mem
          s (some a) port dst = ok r := by
        unfold Udp.acquiring_of Udp.acquiring_sender
        rw [← UdpLayerMemory.with_boot mem hs.boot.mode]
        simp [bootstrap_send_eq, hbs, hr]
      refine ⟨r, hfa, fun hn a' ha' _ => ?_, fun j hj => ?_⟩
      · subst hn
        cases hany : q.host.bootstrap.any (fun p => p.port == port.val)
        · rfl
        · exfalso
          rw [List.any_eq_true] at hany
          obtain ⟨p, hp, hpp⟩ := hany
          obtain ⟨i, si, hbat, rfl⟩ := (hs.boot.ports p).1 hp
          have hi := hbat.lt
          have hsi := hbat.row
          have hpi := hbat.bound
          have hbi := hbat.acquiring
          have hcb := hbat.boot
          have hport : si.port = port := by
            simp only [portOfSock, beq_iff_eq] at hpp
            exact UScalar.eq_of_val_eq hpp
          have := hans.some_iff.2 ⟨by rw [hcb]; rfl, i, si,
            { below := hi, row := hsi, port_eq := hport, port_ne := by rw [← hport]; exact hpi,
              acquiring := hbi }⟩
          simp at this
      · obtain ⟨sj, hat⟩ := hans.held j hj
        have hacq : acquiringOf c.boot = true := (hans.some_iff.1 (by rw [hj]; rfl)).1
        refine ⟨a, sj,
          { src := rfl, boot_send := hbs, lt := hat.below, row := hat.row, port_eq := hat.port_eq,
            port_ne := hat.port_ne, acquiring := hat.acquiring, boot := ?_ }⟩
        cases hcb : c.boot
        · rw [hcb] at hacq; cases hacq
        · rfl

/-- An IPv4 address whose octets are all zero is 0.0.0.0. -/
theorem v4_zero_of {u : Std.Array U8 4#usize} (hz : (toAddress (.V4 u)).zero = true) :
    core.num.U32.from_be_bytes u = 0#u32 := by
  obtain ⟨o, hl⟩ := v4_list u
  have hn := v4_num u o.b0 o.b1 o.b2 o.b3 hl
  simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hl, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    tn] at hz
  obtain ⟨h0, h1, h2, h3⟩ := hz
  apply UScalar.eq_of_val_eq
  rw [hn]; simp [h0, h1, h2, h3]

/-- An IPv4 address whose octets are all 255 is 255.255.255.255. -/
theorem v4_bcast_of {d : Std.Array U8 4#usize} (hb : (toAddress (.V4 d)).limitedBroadcast = true) :
    core.num.U32.from_be_bytes d = core.num.U32.MAX := by
  obtain ⟨o, hl⟩ := v4_list d
  have hn := v4_num d o.b0 o.b1 o.b2 o.b3 hl
  simp only [toAddress, Udp.Host.Address.limitedBroadcast, hl, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    tn] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  apply UScalar.eq_of_val_eq
  rw [hn, h0, h1, h2, h3]; rfl

/-- `bootSendOf` from the addresses: from the IPv4 unspecified address to the
limited broadcast address. -/
theorem bootSendOf_of {l r : fictionet_core.addresses.Address}
    (hv4 : (toAddress l).isV4 = true) (hz : (toAddress l).zero = true)
    (hb : (toAddress r).limitedBroadcast = true) : bootSendOf .Acquiring l r = true := by
  rcases l with u | u
  · rcases r with d | d
    · simp [bootSendOf, v4_zero_of hz, v4_bcast_of hb]
    · simp [toAddress, Udp.Host.Address.limitedBroadcast] at hb
  · simp [toAddress, Udp.Host.Address.isV4] at hv4

end UdpLayerSim
