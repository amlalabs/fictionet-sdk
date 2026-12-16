import StackProofs.Top.Glue.PollUdpConfiguredDrain

/-! Strict `Queue.check_sources` recheck (`StrictRechecked`, covering checked,
bootstrap, and revoked-bootstrap sends) and full `Udp.check_sources_loop` row-table
reconfiguration (`check_sources_loop_reconfig_body`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section CheckSourcesLoop

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsCheck (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

abbrev StrictRechecked := UdpQueue.QueueRechecked

private theorem toAddress_v4_inj {x y : Std.Array U8 4#usize} (h : toAddress (.V4 x) = toAddress (.V4 y)) : x = y := by
  unfold toAddress at h; exact Std.Array.ext _ _ (octs_inj (Udp.Host.Address.v4.inj h))

private theorem toAddress_v6_inj {x y : Std.Array U8 16#usize} (h : toAddress (.V6 x) = toAddress (.V6 y)) : x = y := by
  unfold toAddress at h; exact Std.Array.ext _ _ (octs_inj (Udp.Host.Address.v6.inj h))

private theorem checkedSource_of_hostAddr {cNew : Cfg} (hOk : CfgOk cNew)
    {l r : fictionet_core.addresses.Address} (hFam : same_family l r = ok true)
    (hMem : toAddress l ∈ hostAddressesOf cNew) :
    resolved l cNew.s4 cNew.s6 = ok l ∧
    UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs l = .Held ∧
    (source_ok l r cNew.s4 cNew.s6 = ok true ∨ OtherAddr cNew.addrs l r) := by
  cases l with
  | V4 u =>
    cases r with
    | V6 _ => simp [same_family] at hFam
    | V4 v =>
      have hOr : (cNew.s4 ≠ 0#u32 ∧ core.num.U32.from_be_bytes u = cNew.s4) ∨
          (core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ cNew.addrs.v4.val) := by
        simp only [hostAddressesOf, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne] at hMem
        rcases hMem with ((h1 | h2) | ⟨x, ⟨hxMem, hxNe⟩, hxEq⟩) | ⟨x, _, hxEq⟩
        · by_cases h0 : cNew.s4 = 0#u32
          · simp [h0] at h1
          · simp only [h0, ↓reduceIte, List.mem_singleton] at h1
            left; exact ⟨h0, by rw [toAddress_v4_inj h1, from_to_u32]⟩
        · by_cases h0 : cNew.s6 = 0#u128
          · simp [h0] at h2
          · simp [h0, toAddress] at h2
        · right; rw [toAddress_v4_inj hxEq.symm, from_to_u32]; exact ⟨hxNe, hxMem⟩
        · simp [toAddress] at hxEq
      rcases hOr with ⟨h0, hEq⟩ | ⟨h0, hIn⟩
      · have hne0 : core.num.U32.from_be_bytes u ≠ 0#u32 := hEq ▸ h0
        have hng : UdpEffect.isGroup4 cNew.s4 = false := by
          have := hOk.s4_not_group h0; rw [UdpEffect.group4_eq] at this; exact Library.ok_inj this
        exact ⟨by unfold resolved; simp [lift, hne0],
          by simp [UdpEffect.checkOf, UdpEffect.checkHeld, UdpEffect.holdsOf, h0, hng, hEq],
          Or.inl (by unfold source_ok; simp [lift, h0, hEq, UdpEffect.group4_eq, hng])⟩
      · exact ⟨by unfold resolved; simp [lift, h0],
          (check_held_of_other cNew.s4 cNew.s6 cNew.addrs (.V4 u) (.V4 v) ⟨h0, hIn⟩).1, Or.inr ⟨h0, hIn⟩⟩
  | V6 u =>
    cases r with
    | V4 _ => simp [same_family] at hFam
    | V6 v =>
      have hOr : (cNew.s6 ≠ 0#u128 ∧ core.num.U128.from_be_bytes u = cNew.s6) ∨
          (core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ cNew.addrs.v6.val) := by
        simp only [hostAddressesOf, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne] at hMem
        rcases hMem with ((h1 | h2) | ⟨x, _, hxEq⟩) | ⟨x, ⟨hxMem, hxNe⟩, hxEq⟩
        · by_cases h0 : cNew.s4 = 0#u32
          · simp [h0] at h1
          · simp [h0, toAddress] at h1
        · by_cases h0 : cNew.s6 = 0#u128
          · simp [h0] at h2
          · simp only [h0, ↓reduceIte, List.mem_singleton] at h2
            left; exact ⟨h0, by rw [toAddress_v6_inj h2, from_to_u128]⟩
        · simp [toAddress] at hxEq
        · right; rw [toAddress_v6_inj hxEq.symm, from_to_u128]; exact ⟨hxNe, hxMem⟩
      rcases hOr with ⟨h0, hEq⟩ | ⟨h0, hIn⟩
      · have hne0 : core.num.U128.from_be_bytes u ≠ 0#u128 := hEq ▸ h0
        have hng : UdpEffect.isGroup6 cNew.s6 = false := by
          have := hOk.s6_not_group h0; rw [UdpEffect.group6_eq] at this; exact Library.ok_inj this
        exact ⟨by unfold resolved; simp [lift, hne0],
          by simp [UdpEffect.checkOf, UdpEffect.checkHeld, UdpEffect.holdsOf, h0, hng, hEq],
          Or.inl (by unfold source_ok; simp [lift, h0, hEq, UdpEffect.group6_eq, hng])⟩
      · exact ⟨by unfold resolved; simp [lift, h0],
          (check_held_of_other cNew.s4 cNew.s6 cNew.addrs (.V6 u) (.V6 v) ⟨h0, hIn⟩).1, Or.inr ⟨h0, hIn⟩⟩

private theorem sendOf_of_strictRechecked {cOld cNew : Cfg} {pay : List U8} {m m' : Meta} {p : Udp.Host.Taken}
    (hOkOld : CfgOk cOld) (hOkNew : CfgOk cNew) (hBoot : cNew.boot = cOld.boot)
    (hRec : StrictRechecked cNew.s4 cNew.s6 cNew.addrs m m') (hSend : SendOf cOld pay m p)
    (hCompat : ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf cNew ∧ Udp.Host.sendSource (sendFactsOf cNew [] [] p.req) p.req = some a))) :
    SendOf cNew pay m' p := by
  obtain ⟨hRest, hEnt⟩ := hRec; obtain ⟨o, ho⟩ := hSend.outbound
  rw [hRest]; rw [ho.entry] at hEnt
  rcases ho.source with hcs | hbs | hrv
  · have hnu := hcs.specified; have hnr := hcs.not_revoked
    have hEnt' : ∃ sc', m'.entry = .Outbound o.srcPort sc' o.tos o.ttl o.df ∧
        (same_family m.local m.remote = ok true →
          recheckOf m.local o.check (UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local) = sc') := by
      cases hsc : o.check with
      | Unspecified => exact absurd hsc hnu
      | Revoked => exact absurd hsc hnr
      | Unchecked => simpa [hsc] using hEnt
      | Held => simpa [hsc] using hEnt
      | Withdrawn => simpa [hsc] using hEnt
    obtain ⟨sc', hEnt', hChk⟩ := hEnt'
    have hsf : same_family m.local m.remote = ok true := by
      rcases hcs.held with h5 | ⟨hoth, -⟩
      · revert h5; unfold source_ok; rcases m.local with x | x <;> rcases m.remote with y | y <;> simp [same_family]
      · exact (check_held_of_other cOld.s4 cOld.s6 cOld.addrs m.local m.remote hoth).2
    have hNotZero : (toAddress m.local).zero = false := by
      obtain ⟨_, hsfOld⟩ := src_facts hOkOld (hcs.held.imp id And.left) hcs.resolved
      exact hsfOld.not_zero
    obtain ⟨a, hRep, hCase⟩ := hCompat
    have haEq : a = toAddress m.local := Option.some.inj (hRep.symm.trans hSend.reported); subst haEq
    have hHostNew : toAddress m.local ∈ hostAddressesOf cNew ∧
        Udp.Host.sendSource (sendFactsOf cNew [] [] p.req) p.req = some (toAddress m.local) := by
      rcases hCase with ⟨_, _, hZero⟩ | hGood
      · rw [hNotZero] at hZero; cases hZero
      · exact hGood
    obtain ⟨hResNew, hHeldNew, hSrcOkOrOther⟩ := checkedSource_of_hostAddr hOkNew hsf hHostNew.1
    have hScHeld : sc' = .Held := by rw [← hChk hsf, hHeldNew, recheckOf_held]
    have hCheckedNew : CheckedSource cNew { m with entry := m'.entry } sc' :=
      ⟨(by rw [hScHeld]; intro h; cases h), (by rw [hScHeld]; intro h; cases h), hResNew,
        hSrcOkOrOther.imp id (fun hoth => ⟨hoth, hScHeld⟩)⟩
    have hSameRev : revokedEntry { m with entry := m'.entry } = revokedEntry m := by
      have hEntM : ({ m with entry := m'.entry } : Meta).entry = .Outbound o.srcPort sc' o.tos o.ttl o.df := hEnt'
      rw [Bool.eq_iff_iff, revokedEntry_iff hEntM, revokedEntry_iff ho.entry]
      exact ⟨fun h => absurd h (by rw [hScHeld]; intro h; cases h), fun h => absurd h hnr⟩
    exact { outbound := ⟨{ o with check := sc' }, ⟨hEnt', ho.src_port, ho.tos, ho.ttl, ho.df, Or.inl hCheckedNew⟩⟩
            destination := hSend.destination
            dst_port := hSend.dst_port
            data := hSend.data
            no_options := hSend.no_options
            reported := hSend.reported
            source := hHostNew.2
            fits := hSend.fits
            ended := (by rw [hSameRev]; exact hSend.ended) }
  · have hmEq : { m with entry := m'.entry } = m := by
      rw [show m'.entry = m.entry by simpa [hbs.unspecified, ho.entry] using hEnt]
    rw [hmEq]
    exact { outbound := ⟨o, ⟨ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, Or.inr (Or.inl
              ⟨hbs.unspecified, hBoot.trans hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, hbs.asked⟩)⟩⟩
            destination := hSend.destination
            dst_port := hSend.dst_port
            data := hSend.data
            no_options := hSend.no_options
            reported := hSend.reported
            source := (by simp [Udp.Host.sendSource, hbs.asked])
            fits := hSend.fits
            ended := hSend.ended }
  · have hmEq : { m with entry := m'.entry } = m := by
      rw [show m'.entry = m.entry by simpa [hrv.revoked, ho.entry] using hEnt]
    rw [hmEq]; have hb := hrv.boot
    exact { outbound := ⟨o, ⟨ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, Or.inr (Or.inr
              ⟨hrv.revoked, ⟨hb.unspecified, hBoot.trans hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩⟩)⟩⟩
            destination := hSend.destination
            dst_port := hSend.dst_port
            data := hSend.data
            no_options := hSend.no_options
            reported := hSend.reported
            source := (by simp [Udp.Host.sendSource, hb.asked])
            fits := hSend.fits
            ended := hSend.ended }

private theorem check_source_row_reconfig {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld cNew : Cfg} (hOkOld : CfgOk cOld) (hOkNew : CfgOk cNew)
    (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    (s : Socket U P) {g : List Udp.Host.Taken}
    (htx : ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst cOld s.tx g es met pay)
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad cNew.addrs)
    (hCompat : ∀ p ∈ g, ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf cNew ∧ Udp.Host.sendSource (sendFactsOf cNew [] [] p.req) p.req = some a))) :
    ∃ s', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst s cNew.s4 cNew.s6 ad = ok s' ∧
      CheckSourceOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst cNew s s' g := by
  obtain ⟨es, met, pay, ht⟩ := htx
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM cNew.s4 cNew.s6 ad cNew.addrs reads s.tx.start s.tx.len (Slice.len met)
      (by rw [slice_len_val]; exact ht.view.entries) (by rw [slice_len_val]; exact ht.view.room)
      (by rw [slice_len_val]; exact ht.view.start) (by rw [slice_len_val]; exact ht.view.fitsM)
      es ht.view.len.symm s.tx.len.val 0#usize s.tx.meta met (by simp) (by scalar_tac) ht.view.hmeta
      (by rw [slice_len_val]) (fun j hj _ => by rw [slice_len_val]; exact ht.view.slots j hj)
  have hloop := hCheck.call
  have hmt' := hCheck.metas
  have hml' := hCheck.length
  have hafter := hCheck.after
  have hex : ∀ j (hj : j < es.length), ∃ m', met'.val[(s.tx.start.val + j) % met.length]? = some m' ∧
      StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[j] m' := fun j hj => by
    have := hafter j hj (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have hStrict : List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) es es' := by
    have go : ∀ (l1 l2 : List Meta), l1.length = l2.length →
        (∀ j (hj1 : j < l1.length) (hj2 : j < l2.length), StrictRechecked cNew.s4 cNew.s6 cNew.addrs l1[j] l2[j]) →
        List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) l1 l2 := by
      intro l1; induction l1 with
      | nil => intro l2 hl _; cases l2 with | nil => exact .nil | cons _ _ => simp at hl
      | cons a l1 ih =>
        intro l2 hl hall; cases l2 with
        | nil => simp at hl
        | cons b l2 =>
          exact .cons (hall 0 (by simp) (by simp))
            (ih l2 (by simpa using hl) (fun j hj1 hj2 => hall (j + 1) (by simpa using hj1) (by simpa using hj2)))
    exact go es es' hEsLen.symm (fun j hj1 _ => by simp only [es', List.getElem_ofFn]; exact hgRec j hj1)
  have hLayout : UdpRing.Layout pay.length s.tx.tail.val (es'.map UdpQueue.run) := by
    have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEsLen])
      intro j hj1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec j (by simpa [hEsLen] using hj1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact ht.view.layout
  have hView' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { s.tx with «meta» := t' } es' met' pay :=
    ⟨hmt', ht.view.hpay, hml' ▸ ht.view.entries, (by rw [hEsLen]; exact ht.view.len),
      hml' ▸ ht.view.room, hml' ▸ ht.view.start,
      (fun j hj => by rw [hml']; simp only [es', List.getElem_ofFn]; exact hgSlot j (hEsLen ▸ hj)),
      hLayout, ht.view.fitsP, hml' ▸ ht.view.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst s.tx cNew.s4 cNew.s6 ad = ok { s.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [ht.view.hmeta, bind_ok, hloop]
  have hSends' : List.Forall₂ (SendOf cNew pay.val) es' g := by
    let rec go {xs ys : List Meta} {ps : List Udp.Host.Taken} :
        List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) xs ys → List.Forall₂ (SendOf cOld pay.val) xs ps →
        (∀ p ∈ ps, ∃ a, p.source = some a ∧ ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
          (a ∈ hostAddressesOf cNew ∧ Udp.Host.sendSource (sendFactsOf cNew [] [] p.req) p.req = some a))) →
        List.Forall₂ (SendOf cNew pay.val) ys ps
      | .nil, .nil, _ => .nil
      | .cons h1 h2, .cons h3 h4, hC =>
          .cons (sendOf_of_strictRechecked hOkOld hOkNew hBoot h1 h3 (hC _ List.mem_cons_self))
            (go h2 h4 (fun x hx => hC x (List.mem_cons_of_mem _ hx)))
    exact go hStrict ht.sends hCompat
  have hTx' : ∃ es' met' pay', TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      cNew { s.tx with «meta» := t' } g es' met' pay' := ⟨es', met', pay, ⟨hView', hCap ▸ ht.cap, hSends'⟩⟩
  rcases ha : s.address with _ | a'
  · let sOut : Socket U P :=
      { s with
        address := none,
        checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)),
        checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8)),
        tx := { s.tx with «meta» := t' } }
    exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
      ⟨rfl, ha.symm, rfl, rfl, rfl, rfl, rfl, rfl, hTx'⟩⟩
  · rcases a' with o | o
    · let sOut : Socket U P :=
        { s with
          checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o),
          checked6 := .Unchecked,
          tx := { s.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTx'⟩⟩
    · let sOut : Socket U P :=
        { s with
          checked4 := .Unchecked,
          checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o),
          tx := { s.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTx'⟩⟩

theorem filterMap_row_eq_pendingAtRow (tagged : List (Usize × Udp.Host.PendingSend)) (j : Usize) :
    (tagged.filterMap fun e => if e.1.val = j.val then some e.2.taken else none) =
      (pendingAtRow j tagged).map Udp.Host.PendingSend.taken := by
  induction tagged with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = j
    · simp only [pendingAtRow, List.filterMap_cons, hx, ↓reduceIte, List.map_cons]; exact congrArg _ ih
    · have hne : x.1.val ≠ j.val := fun eq => hx (UScalar.eq_of_val_eq eq)
      simpa only [pendingAtRow, List.filterMap_cons, hx, hne, ↓reduceIte] using ih

theorem check_sources_loop_reconfig_body {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRowsCheck mem)) (hRows : RowsOk (uRowsCheck mem))
    {cOld cNew : Cfg} {n : Usize} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)} (base : UdpState)
    (hOkNew : CfgOk cNew) (hCap : cNew.cap = cOld.cap) (hEph : cNew.ephemeralKey = cOld.ephemeralKey)
    (hSlots : cNew.slotCount = cOld.slotCount) (hBoot : cNew.boot = cOld.boot)
    (hS4 : base.source4 = cNew.s4) (hS6 : base.source6 = cNew.s6) (hZ4 : base.size4_max = cNew.z4)
    (hZ6 : base.size6_max = cNew.z6) (hReads : UdpEffect.ReadsAs mem.AddressListInst base.addresses cNew.addrs)
    (hCompat : QueueSourcesCompatible cNew q.udp)
    (hNotUnfit : base.send_error = none ∨ base.send_error_at ≠ UNFIT) :
    ∀ t i out, Udp.check_sources_loop mem t cNew.s4 cNew.s6 base.addresses n i = ok out →
      (∀ j sock, j.val < n.val → (uRowsCheck mem).row t j = ok (some sock) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          (if j.val < i.val then cNew else cOld) q.udp ups j sock ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken)) →
      (∀ j, j.val < n.val → (uRowsCheck mem).row t j = ok none →
        (pendingAtRow j tagged).map Udp.Host.PendingSend.taken = [] ∧ handlePort ups j = nullPort) →
      (uRowsCheck mem).count t = ok n → Udp.Host.udpSlotCount (uRowsCheck mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsCheck mem).row t j = ok (some sj) →
        (uRowsCheck mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k => (tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none))).Perm q.udp.sending →
      (∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      CfgOk cOld → q.agrees → tagged.map Prod.snd = q.pending →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsCheck mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsCheck mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      UdpSizeNormalBody mem cNew { base with rows := out } q ups n tagged := by
  apply Udp.check_sources_loop.fixpoint_induct mem cNew.s4 cNew.s6 base.addresses n
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      (∀ j sock, j.val < n.val → (uRowsCheck mem).row t j = ok (some sock) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          (if j.val < i.val then cNew else cOld) q.udp ups j sock ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken)) →
      (∀ j, j.val < n.val → (uRowsCheck mem).row t j = ok none →
        (pendingAtRow j tagged).map Udp.Host.PendingSend.taken = [] ∧ handlePort ups j = nullPort) →
      (uRowsCheck mem).count t = ok n → Udp.Host.udpSlotCount (uRowsCheck mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsCheck mem).row t j = ok (some sj) →
        (uRowsCheck mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k => (tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none))).Perm q.udp.sending →
      (∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      CfgOk cOld → q.agrees → tagged.map Prod.snd = q.pending →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsCheck mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsCheck mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      UdpSizeNormalBody mem cNew { base with rows := out } q ups n tagged)
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run hFifo hNone hCnt hSlotsT hPorts hNodup hApart hHeld hErrs hSent hPerm hFar hBootT hBootM hEphT hOkOld hAg hQm hHeads hTails hTagP hEmptyR
    dsimp only at run; split at run
    · rename_i hlt
      obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
      obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run; obtain ⟨i1, hi1, run⟩ := Library.bind_ok_inv run
      obtain ⟨v1, hv1, hv1Val⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (hv1.symm.trans hi1)
      have hi1Val : i1.val = i.val + 1 := by rw [hv1Val]; rfl
      cases o with
      | none =>
        cases Library.ok_inj hupd; rw [hRows.none_back t i back hrm] at run
        obtain ⟨_, _, hreadI, hmutI⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmutI.symm.trans hrm)).1
        refine ih t i1 out run (fun j sj hj hrowj => ?_) hNone hCnt hSlotsT hPorts hNodup hApart hHeld hErrs hSent hPerm hFar hBootT hBootM hEphT hOkOld hAg hQm hHeads hTails hTagP hEmptyR
        by_cases hjlt : j.val < i.val
        · have hjlt1 : j.val < i1.val := by omega
          simpa only [hjlt1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
        · by_cases hjeq : j = i
          · subst hjeq; rw [hreadI] at hrowj; cases Library.ok_inj hrowj
          · have hnot1 : ¬ j.val < i1.val := by intro h; exact hjeq (UScalar.eq_of_val_eq (by omega))
            simpa only [hnot1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
      | some sock =>
        obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
        obtain ⟨_, _, hread, hmut⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        have hRowI := hFifo i sock hlt hread; simp only [lt_irrefl, ↓reduceIte] at hRowI
        have hCompatRow : ∀ p ∈ (pendingAtRow i tagged).map Udp.Host.PendingSend.taken,
            ∃ a, p.source = some a ∧ ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
              (a ∈ hostAddressesOf cNew ∧ Udp.Host.sendSource (sendFactsOf cNew [] [] p.req) p.req = some a)) := by
          intro p hp; apply hCompat p; rw [← hAg, ← hQm, List.map_map]
          obtain ⟨pkt, hpkt, rfl⟩ := List.mem_map.mp hp; obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hpkt
          split at heEq
          · cases Option.some.inj heEq; exact List.mem_map.mpr ⟨e, heMem, rfl⟩
          · cases heEq
        obtain ⟨sockSim, hckSim, hcs⟩ := check_source_row_reconfig hM hOkOld hOkNew hCap hBoot sock hRowI.tx base.addresses hReads hCompatRow
        obtain rfl := Library.ok_inj (hck.symm.trans hckSim)
        have hwrit := hRows.law.write t i sock back hrm sock'
        have hpo : portOfSock sock' = portOfSock sock := by simp [portOfSock, hcs.port, hcs.address, hcs.remote]
        have hRowNew : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            cNew q.udp ups i sock' ((pendingAtRow i tagged).map Udp.Host.PendingSend.taken) := by
          obtain ⟨esR, metR, payR, hrq⟩ := hRowI.rx
          have hent : heldOfEntry sock' payR.val = heldOfEntry sock payR.val := by funext m; simp [heldOfEntry, hpo, hcs.port]
          exact ⟨(by rw [hRowI.handle, hcs.port, hpo]),
            ⟨esR, metR, payR, ⟨(by rw [hcs.rx]; exact hrq.view), hCap ▸ hrq.cap, hrq.datagrams,
              (fun e => hrq.unbound (by rw [← hcs.port]; exact e)),
              (fun e => by rw [hent, hpo]; exact hrq.held (by rw [← hcs.port]; exact e))⟩⟩,
            hcs.tx⟩
        refine ih (back (some sock')) i1 out run ?_ ?_ (hwrit.count.trans hCnt)
          ((udpSlotCount_row_mut (uRowsCheck mem) hRows hCnt hread hrm).trans hSlotsT) ?_ hNodup ?_ hHeld hErrs hSent hPerm hFar ?_ hBootM hEphT hOkOld hAg hQm ?_ hTails ?_ ?_
        · intro j sj hj hrowj; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            have hj1 : j.val < i1.val := by omega
            simpa only [hj1, ↓reduceIte] using hRowNew
          · rw [ite_eq_right e] at hrowj
            by_cases hjlt : j.val < i.val
            · have hj1 : j.val < i1.val := by omega
              simpa only [hj1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
            · have hnot1 : ¬ j.val < i1.val := by intro h; exact e (UScalar.eq_of_val_eq (by omega))
              simpa only [hnot1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
        · intro j hj hrowj; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; simp at hrowj
          · rw [ite_eq_right e] at hrowj; exact hNone j hj hrowj
        · intro p; rw [hPorts p]; constructor
          · rintro ⟨j, sj, hb, rfl⟩; by_cases e : j = i
            · subst e; have hbr := hb.row; rw [hread, ok.injEq, Option.some.injEq] at hbr; subst sj
              exact ⟨j, sock', ⟨hb.lt, by rw [hwrit.rows j]; simp, by rw [hcs.port]; exact hb.bound⟩, hpo.symm⟩
            · exact ⟨j, sj, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right e]; exact hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨j, sj, hb, rfl⟩; have hr := hb.row; rw [hwrit.rows j] at hr
            by_cases e : j = i
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
              exact ⟨j, sock, ⟨hb.lt, hread, by rw [← hcs.port]; exact hb.bound⟩, hpo⟩
            · rw [ite_eq_right e] at hr; exact ⟨j, sj, ⟨hb.lt, hr, hb.bound⟩, rfl⟩
        · intro j k sj sk hj hk hsj hsk hpj hpk hjk; rw [hwrit.rows j] at hsj; rw [hwrit.rows k] at hsk
          by_cases ej : j = i <;> by_cases ek : k = i
          · exact absurd (ej.trans ek.symm) hjk
          · subst ej; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsj; subst sj; rw [ite_eq_right ek] at hsk; rw [hpo]
            exact hApart j k sock sk hj hk hread hsk (by rw [← hcs.port]; exact hpj) hpk hjk
          · subst ek; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsk; subst sk; rw [ite_eq_right ej] at hsj; rw [hpo]
            exact hApart j k sj sock hj hk hsj hread hpj (by rw [← hcs.port]; exact hpk) hjk
          · rw [ite_eq_right ej] at hsj; rw [ite_eq_right ek] at hsk; exact hApart j k sj sk hj hk hsj hsk hpj hpk hjk
        · exact boot_replace hBootT rfl i sock sock' hread hwrit.rows hcs.port hcs.bootstrap hcs.address hcs.remote
        · intro j sj hj hrowj hne; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj; rw [hcs.wait_v6]; exact hHeads j sock hj hread (by rwa [← hcs.tx_len])
          · rw [ite_eq_right e] at hrowj; exact hHeads j sj hj hrowj hne
        · intro entry hmem; obtain ⟨hltE, sk, hsk⟩ := hTagP entry hmem; refine ⟨hltE, ?_⟩
          by_cases e : entry.1 = i
          · exact ⟨sock', by rw [hwrit.rows entry.1, ite_eq_left e]⟩
          · exact ⟨sk, by rw [hwrit.rows entry.1, ite_eq_right e]; exact hsk⟩
        · intro j sj hj hrowj hzero; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj; rw [hcs.wait_v6]; exact hEmptyR j sock hj hread (hcs.tx_len.symm.trans hzero)
          · rw [ite_eq_right e] at hrowj; exact hEmptyR j sj hj hrowj hzero
    · rename_i hge; cases Library.ok_inj run
      have hAllNew : ∀ j sj, j.val < n.val → (uRowsCheck mem).row t j = ok (some sj) →
          Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            cNew q.udp ups j sj ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken) := fun j sj hj hr => by
        have hlt : j.val < i.val := by scalar_tac
        simpa only [hlt, ↓reduceIte] using hFifo j sj hj hr
      exact ⟨{
        config := ⟨hS4, hS6, hZ4, hZ6, hReads, hNotUnfit, hOkNew⟩
        ephemeral := ⟨hEph ▸ hEphT.1, hEphT.2⟩
        count := hCnt
        slots := hSlots ▸ hSlotsT
        ports := hPorts
        nodup := hNodup
        apart := hApart
        heldPorts := hHeld
        errs := hErrs
        sentBound := hSent
        rows := ⟨(fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none),
          (fun j sj hj hr => by dsimp only; rw [filterMap_row_eq_pendingAtRow]; exact hAllNew j sj hj hr),
          (fun j hj hr => by dsimp only; rw [filterMap_row_eq_pendingAtRow]; exact hNone j hj hr), hPerm⟩
        far := hFar
        boot := ⟨hBoot ▸ hBootT.mode, (fun p => by
          rw [hBootT.ports p]
          exact ⟨fun ⟨j, sk, hb, hp⟩ => ⟨j, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hBoot.trans hb.boot⟩, hp⟩,
                 fun ⟨j, sk, hb, hp⟩ => ⟨j, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hBoot.symm.trans hb.boot⟩, hp⟩⟩),
          hBootT.acquiring⟩
        bootstrapMode := hBoot ▸ hBootM }, hAg, hQm, hHeads, hAllNew, hTails, hTagP, hEmptyR⟩

end CheckSourcesLoop

#print axioms filterMap_row_eq_pendingAtRow
#print axioms check_sources_loop_reconfig_body

end StackGlue.Poll
