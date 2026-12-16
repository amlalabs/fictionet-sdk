import StackProofs.Top.Glue.PollUdpRetainedMixedComplete
import StackProofs.Top.Glue.PollUdpRetainedSizeReport

/-! Live entry-level invariant (`RetainedSendOf`) and permutation/history
helpers for the snapshot-free retained UDP bundle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedLiveBundleEntry

private theorem addr_v4_ne_zero_live {u : Std.Array U8 4#usize}
    (h : (toAddress (.V4 u)).zero = false) : core.num.U32.from_be_bytes u ≠ 0#u32 := by
  intro h0
  have hbytes : u = core.num.U32.to_be_bytes 0#u32 := by rw [← h0, to_from_u32]
  rw [hbytes] at h
  have h0b : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  have hz : (toAddress (.V4 (core.num.U32.to_be_bytes 0#u32))).zero = true := by
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
  rw [hz] at h; cases h

private theorem addr_v6_ne_zero_live {u : Std.Array U8 16#usize}
    (h : (toAddress (.V6 u)).zero = false) : core.num.U128.from_be_bytes u ≠ 0#u128 := by
  intro h0
  have hbytes : u = core.num.U128.to_be_bytes 0#u128 := by rw [← h0, to_from_u128]
  rw [hbytes] at h
  have h0b : (core.num.U128.to_be_bytes 0#u128).val = List.replicate 16 0#u8 := by
    rw [CodecMeaning.u128_to_be_bytes]; decide
  have hz : (toAddress (.V6 (core.num.U128.to_be_bytes 0#u128))).zero = true := by
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
  rw [hz] at h; cases h

private theorem checkedSource_of_hostAddr_live {cNew : Cfg} (hOk : CfgOk cNew)
    {l r : fictionet_core.addresses.Address} (hFam : same_family l r = ok true)
    (hNonzero : (toAddress l).zero = false) (hMem : toAddress l ∈ hostAddressesOf cNew) :
    resolved l cNew.s4 cNew.s6 = ok l ∧
    UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs l = .Held ∧
    (source_ok l r cNew.s4 cNew.s6 = ok true ∨ OtherAddr cNew.addrs l r) := by
  have hHeld : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs l = .Held :=
    (checkOf_held_iff_mem_hostAddressesOf hOk hNonzero).mpr hMem
  cases l with
  | V4 u =>
    have hne0 := addr_v4_ne_zero_live hNonzero
    cases r with
    | V6 _ => simp [same_family] at hFam
    | V4 _ =>
      refine ⟨by unfold resolved; simp [lift, hne0], hHeld, ?_⟩
      by_cases hEq : core.num.U32.from_be_bytes u = cNew.s4
      · have hS4ne : cNew.s4 ≠ 0#u32 := hEq ▸ hne0
        have hng : UdpEffect.isGroup4 cNew.s4 = false := by
          have := hOk.s4_not_group hS4ne; rw [UdpEffect.group4_eq] at this; exact Library.ok_inj this
        left; unfold source_ok; simp [lift, hS4ne, hEq, UdpEffect.group4_eq, hng]
      · right
        have hH := (holdsOf_iff_mem_hostAddressesOf hOk hNonzero).mpr hMem
        simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
          Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
          UdpEffect.any_heldTest4_iff] at hH
        rcases hH with ⟨_, hSame⟩ | hIn
        · exact absurd hSame hEq
        · exact hIn
  | V6 u =>
    have hne0 := addr_v6_ne_zero_live hNonzero
    cases r with
    | V4 _ => simp [same_family] at hFam
    | V6 _ =>
      refine ⟨by unfold resolved; simp [lift, hne0], hHeld, ?_⟩
      by_cases hEq : core.num.U128.from_be_bytes u = cNew.s6
      · have hS6ne : cNew.s6 ≠ 0#u128 := hEq ▸ hne0
        have hng : UdpEffect.isGroup6 cNew.s6 = false := by
          have := hOk.s6_not_group hS6ne; rw [UdpEffect.group6_eq] at this; exact Library.ok_inj this
        left; unfold source_ok; simp [lift, hS6ne, hEq, UdpEffect.group6_eq, hng]
      · right
        have hH := (holdsOf_iff_mem_hostAddressesOf hOk hNonzero).mpr hMem
        simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
          Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
          UdpEffect.any_heldTest6_iff] at hH
        rcases hH with ⟨_, hSame⟩ | hIn
        · exact absurd hSame hEq
        · exact hIn

/-- Shared permutation lemma: grouping tagged pending sends by row index in
`List.range n.val` is a permutation of the flat list of `taken` records. -/
theorem flatMap_filterMap_perm_map {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (hInside : ∀ e ∈ tagged, e.1.val < n.val) :
    ((List.range n.val).flatMap (fun idx =>
      tagged.filterMap fun e => if e.1.val = idx then some e.2.taken else none)).Perm
        ((tagged.map Prod.snd).map Udp.Host.PendingSend.taken) := by
  have hMapEq : (tagged.map Prod.snd).map Udp.Host.PendingSend.taken =
      tagged.map (fun e => e.2.taken) := by simp [List.map_map]
  rw [hMapEq]
  clear hMapEq
  induction tagged with
  | nil => simp
  | cons hd restT ih =>
    have hLt : hd.1.val < n.val := hInside hd List.mem_cons_self
    have ihP := ih (fun e he => hInside e (List.mem_cons_of_mem _ he))
    have hMemR : hd.1.val ∈ List.range n.val := List.mem_range.mpr hLt
    obtain ⟨a, b', hRange⟩ := List.append_of_mem hMemR
    have hND := List.nodup_append.mp (hRange ▸ (List.nodup_range (n := n.val)))
    have hNotA : hd.1.val ∉ a := fun hA => hND.2.2 hd.1.val hA hd.1.val List.mem_cons_self rfl
    have hNotB : hd.1.val ∉ b' := (List.nodup_cons.mp hND.2.1).1
    have hEqA : a.flatMap (fun k => (hd :: restT).filterMap fun e => if e.1.val = k then some e.2.taken else none) =
        a.flatMap (fun k => restT.filterMap fun e => if e.1.val = k then some e.2.taken else none) :=
      List.flatMap_congr fun k hk => by
        have hne : hd.1.val ≠ k := fun h => hNotA (h ▸ hk)
        simp [hne]
    have hEqB : b'.flatMap (fun k => (hd :: restT).filterMap fun e => if e.1.val = k then some e.2.taken else none) =
        b'.flatMap (fun k => restT.filterMap fun e => if e.1.val = k then some e.2.taken else none) :=
      List.flatMap_congr fun k hk => by
        have hne : hd.1.val ≠ k := fun h => hNotB (h ▸ hk)
        simp [hne]
    rw [hRange] at ihP ⊢
    rw [List.flatMap_append, List.flatMap_cons] at ihP ⊢
    rw [hEqA, hEqB]
    simp only [List.filterMap_cons, ↓reduceIte, List.cons_append]
    exact List.perm_middle.trans (List.Perm.cons _ ihP)

/-- Append events and boundary history items in `retainedUdpForm`. -/
theorem kept_append_retained_events {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l events : List RetainedUdpEvent} {h step : List UdpPullHistoryItem}
    (before : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ events))
    (below : events.flatMap (retainedUdpForm facts₀ c₀).below = tookBelow udpPullReading h step)
    (above : events.flatMap (retainedUdpForm facts₀ c₀).above = tookAbove udpPullReading h step)
    (up : List.Forall₂ udpPullReading.up (ups step) ((retainedUdpForm facts₀ c₀).madeUp events))
    (down : List.Forall₂ udpPullReading.down (downs step) ((retainedUdpForm facts₀ c₀).madeDown events)) :
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ events) (h ++ step) := by
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, below]
    simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] h step).symm
  · rw [List.flatMap_append, before.above, above]
    simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] h step).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]; exact forall₂_append before.up up
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]; exact forall₂_append before.down down

/-- Live retained send-entry invariant directly on the current configuration `c`
and current native metadata `m` (no pre-check ghost snapshot needed): carries
wire/metadata fields, accepted-source provenance (`RetainedAcceptedEntry`), and
the exact `SourceCheck` classification at `c` (`.Unspecified`, `.Revoked`,
`.Held`, or `.Withdrawn`; never `.Unchecked`). -/
structure RetainedSendOf (c : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (pay : List U8) (m : Meta) (ps : Udp.Host.PendingSend) : Prop where
  outbound : ∃ o : Outbound,
    m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df ∧
    o.srcPort.val = ps.request.srcPort ∧
    o.tos.val = Udp.Host.sendTos ps.request.tos ∧
    o.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl ∧
    Udp.Host.udpDfMode o.df = ps.request.dfMode ∧
    (BootSource c m ps.request o.check ∨
     RevokedSource c m ps.request o.check ∨
     (o.check = .Held ∧ CheckedSource c m .Held ∧
       (toAddress m.local).zero = false ∧ toAddress m.local ∈ hostAddressesOf c) ∨
     (o.check = .Withdrawn ∧ (toAddress m.local).zero = false ∧
       toAddress m.local ∉ hostAddressesOf c ∧
       UdpEffect.checkOf c.s4 c.s6 c.addrs m.local = .Unchecked))
  destination : toAddress m.remote = ps.request.destination
  dst_port : m.port.val = ps.request.dstPort
  data : octs (octetsOf pay m) = ps.request.data
  no_options : ps.request.options = [] ∧ ps.request.receiverLimit = none
  reported : ps.taken.source = some (toAddress m.local)
  fits : m.len.val + 8 ≤ Udp.maxLength
  ended : ps.taken.ended = revokedEntry m
  sameFamily : same_family m.local m.remote = ok true
  accepted : RetainedAcceptedEntry c ports boots m ps

/-- Any `SendOf` entry with `RetainedAcceptedEntry` provenance satisfies
`RetainedSendOf` at the same configuration. -/
theorem RetainedSendOf.of_sendOf {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (hOk : CfgOk c)
    (hSend : SendOf c pay m ps.taken)
    (hAcc : RetainedAcceptedEntry c ports boots m ps) :
    RetainedSendOf c ports boots pay m ps := by
  obtain ⟨o, ho⟩ := hSend.outbound
  have hFam : same_family m.local m.remote = ok true := by
    rcases ho.source with hcs | hbs | hrv
    · rcases hcs.held with h5 | ⟨hoth, -⟩
      · revert h5; unfold source_ok
        rcases m.local with x | x <;> rcases m.remote with y | y <;> simp [same_family]
      · exact (check_held_of_other c.s4 c.s6 c.addrs m.local m.remote hoth).2
    · exact same_family_of_bootSend hbs.boot_send
    · exact same_family_of_bootSend hrv.boot.boot_send
  have hKind :
      BootSource c m ps.request o.check ∨
      RevokedSource c m ps.request o.check ∨
      (o.check = .Held ∧ CheckedSource c m .Held ∧
        (toAddress m.local).zero = false ∧ toAddress m.local ∈ hostAddressesOf c) ∨
      (o.check = .Withdrawn ∧ (toAddress m.local).zero = false ∧
        toAddress m.local ∉ hostAddressesOf c ∧
        UdpEffect.checkOf c.s4 c.s6 c.addrs m.local = .Unchecked) := by
    rcases ho.source with hcs | hbs | hrv
    · obtain ⟨_, hSF⟩ := src_facts hOk (hcs.held.imp id And.left) hcs.resolved
      rcases hAcc.origin with ⟨_, hUR, _, _, _⟩ | ⟨_, sc0, hTag, hNz, _, _⟩
      · rcases hUR with hU | hR
        · exact absurd (Entry.Outbound.inj (ho.entry.symm.trans hU)).2.1 hcs.specified
        · exact absurd (Entry.Outbound.inj (ho.entry.symm.trans hR)).2.1 hcs.not_revoked
      · have hEq : o.check = sc0 := (Entry.Outbound.inj (ho.entry.symm.trans hTag.1)).2.1
        have hScH : sc0 = .Held := hTag.2.2.2.mpr hSF.host
        have hOH : o.check = .Held := hEq.trans hScH
        exact Or.inr (Or.inr (Or.inl ⟨hOH, hOH ▸ hcs, hNz, hSF.host⟩))
    · exact Or.inl hbs
    · exact Or.inr (Or.inl hrv)
  exact ⟨⟨o, ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, hKind⟩,
    hSend.destination, hSend.dst_port, hSend.data, hSend.no_options,
    hSend.reported, hSend.fits, hSend.ended, hFam, hAcc⟩

/-- Updating `(z4, z6)` preserves `RetainedSendOf` verbatim. -/
theorem RetainedSendOf.with_sizes {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend} {z4 z6 : Usize}
    (h : RetainedSendOf c ports boots pay m ps) :
    RetainedSendOf { c with z4 := z4, z6 := z6 } ports boots pay m ps := by
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  obtain ⟨fAcc, out, hw, hAl, hWire⟩ := h.accepted.accepted
  have hAcc' : RetainedAcceptedEntry { c with z4 := z4, z6 := z6 } ports boots m ps :=
    ⟨h.accepted.reported,
     ⟨fAcc, out, hw, hAl, hWire.trans (sameWireSendFacts_of_sendFactsOf c { c with z4 := z4, z6 := z6 }
       ports boots ports boots ps.request)⟩,
     by
       rcases h.accepted.origin with hB | ⟨o0, sc0, hTag, hNz, hGrp, hNE⟩
       · exact Or.inl hB
       · exact Or.inr ⟨o0, sc0, ⟨hTag.1, hTag.2.1, hTag.2.2.1, hTag.2.2.2⟩, hNz, hGrp, hNE⟩⟩
  refine ⟨⟨o, hEnt, hSp, hTos, hTtl, hDf, ?_⟩, h.destination, h.dst_port, h.data,
    h.no_options, h.reported, h.fits, h.ended, h.sameFamily, hAcc'⟩
  rcases hKind with hbs | hrv | ⟨hH, hcs, hNz, hMem⟩ | ⟨hW, hNz, hAbs, hChk⟩
  · exact Or.inl ⟨hbs.unspecified, hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, hbs.asked⟩
  · exact Or.inr (Or.inl ⟨hrv.revoked, ⟨hrv.boot.unspecified, hrv.boot.acquiring,
      hrv.boot.v4, hrv.boot.zero, hrv.boot.boot_send, hrv.boot.asked⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hH, ⟨hcs.specified, hcs.not_revoked, hcs.resolved, hcs.held⟩, hNz, hMem⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hW, hNz, hAbs, hChk⟩))

/-- The native `fits_family` check on a `RetainedSendOf` entry agrees with the
RFC `SendFits` predicate at the live configuration `c`. -/
theorem RetainedSendOf.fits_family_iff {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports boots pay m ps)
    (hBounds : m.offset.val + m.len.val ≤ pay.length) :
    fits_family m.remote m.len c.z4 c.z6 = ok true ↔
      Udp.Host.SendFits (sendFactsOf c ports boots ps.request) ps.request := by
  obtain ⟨o, _, hSrc, _, _, _, _⟩ := h.outbound
  have hLen : ps.request.data.length = m.len.val := by
    rw [← h.data, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hFam : ps.request.destination.isV4 =
      (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← h.destination]; cases m.remote <;> rfl
  have hMms : (sendFactsOf c ports boots ps.request).mmsS =
      (match m.remote with | .V4 _ => c.z4.val | .V6 _ => c.z6.val) := by
    change (if ps.request.destination.isV4 then c.z4.val else c.z6.val) = _
    rw [hFam]; cases m.remote <;> rfl
  obtain ⟨b, hb, hbFit⟩ := UdpLayerSend.fits_family_rfc m.remote m.len c.z4 c.z6
    (sendFactsOf c ports boots ps.request) ps.request hFam hLen
    h.no_options.1 rfl (by rw [← hSrc]; exact o.srcPort.hBounds)
    (by rw [← h.dst_port]; exact m.port.hBounds) rfl (by
      revert hFam
      generalize m.remote = remote at hMms ⊢
      cases remote <;> exact fun _ => hMms)
  rw [hb, Result.ok.injEq]
  exact hbFit

/-- Rechecking a `RetainedSendOf` entry under `StrictRechecked` preserves
`RetainedSendOf` at the new configuration `c₂` (covering `Held → Held`,
`Held → Withdrawn`, `Withdrawn → Withdrawn`, `Withdrawn → Held`,
`Unspecified → Unspecified`, and `Revoked → Revoked`). -/
theorem RetainedSendOf.recheck {c₁ c₂ : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m m' : Meta} {ps : Udp.Host.PendingSend}
    (hOk₂ : CfgOk c₂) (hBoot : c₂.boot = c₁.boot)
    (hRec : StrictRechecked c₂.s4 c₂.s6 c₂.addrs m m')
    (h : RetainedSendOf c₁ ports boots pay m ps) :
    RetainedSendOf c₂ ports boots pay m' ps := by
  have ⟨hRest, hEntRec⟩ := hRec
  have hLoc : m'.local = m.local := by rw [hRest]
  have hRem : m'.remote = m.remote := by rw [hRest]
  have hPort : m'.port = m.port := by rw [hRest]
  have hOff : m'.offset = m.offset := by rw [hRest]
  have hLen : m'.len = m.len := by rw [hRest]
  obtain ⟨o, hMEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  obtain ⟨hAcc', hToHeld, hToWith⟩ :=
    retainedAcceptedEntry_recheck hOk₂ hRec h.sameFamily h.accepted
  have hEnd : ps.taken.ended = revokedEntry m' := by
    rw [h.ended]
    rcases hKind with hbs | hrv | ⟨hH, _, hNz, _⟩ | ⟨hW, hNz, _, _⟩
    · have hEq : m'.entry = m.entry := by
        simp only [hMEnt, hbs.unspecified] at hEntRec; rw [hMEnt, hbs.unspecified]; exact hEntRec
      simp [revokedEntry, hEq]
    · have hEq : m'.entry = m.entry := by
        simp only [hMEnt, hrv.revoked] at hEntRec; rw [hMEnt, hrv.revoked]; exact hEntRec
      simp [revokedEntry, hEq]
    · by_cases hMem : toAddress m.local ∈ hostAddressesOf c₂
      · obtain ⟨_, hE2⟩ := hToHeld hNz hMem; rw [hH] at hMEnt; simp [revokedEntry, hMEnt, hE2]
      · obtain ⟨_, hE2⟩ := hToWith hNz hMem; rw [hH] at hMEnt; simp [revokedEntry, hMEnt, hE2]
    · by_cases hMem : toAddress m.local ∈ hostAddressesOf c₂
      · obtain ⟨_, hE2⟩ := hToHeld hNz hMem; rw [hW] at hMEnt; simp [revokedEntry, hMEnt, hE2]
      · obtain ⟨_, hE2⟩ := hToWith hNz hMem; rw [hW] at hMEnt; simp [revokedEntry, hMEnt, hE2]
  have hOrdStep : ∀ (hHW : o.check = .Held ∨ o.check = .Withdrawn)
      (hNz : (toAddress m.local).zero = false),
      ∃ o' : Outbound,
        m'.entry = .Outbound o'.srcPort o'.check o'.tos o'.ttl o'.df ∧
        o'.srcPort.val = ps.request.srcPort ∧ o'.tos.val = Udp.Host.sendTos ps.request.tos ∧
        o'.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl ∧
        Udp.Host.udpDfMode o'.df = ps.request.dfMode ∧
        ((o'.check = .Held ∧ CheckedSource c₂ m' .Held ∧
            (toAddress m'.local).zero = false ∧ toAddress m'.local ∈ hostAddressesOf c₂) ∨
         (o'.check = .Withdrawn ∧ (toAddress m'.local).zero = false ∧
            toAddress m'.local ∉ hostAddressesOf c₂ ∧
            UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs m'.local = .Unchecked)) := by
    intro hHW hNz
    have hEnt' : ∃ sc', m'.entry = .Outbound o.srcPort sc' o.tos o.ttl o.df ∧
        (same_family m.local m.remote = ok true →
          recheckOf m.local o.check (UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs m.local) = sc') := by
      rcases hHW with hH | hW
      · simp only [hMEnt, hH] at hEntRec; simpa [hH] using hEntRec
      · simp only [hMEnt, hW] at hEntRec; simpa [hW] using hEntRec
    obtain ⟨sc', hM'E, hRecEq⟩ := hEnt'
    by_cases hMem : toAddress m.local ∈ hostAddressesOf c₂
    · obtain ⟨hResNew, hHeldNew, hSrcOrOth⟩ := checkedSource_of_hostAddr_live hOk₂ h.sameFamily hNz hMem
      have hScH : sc' = .Held := by rw [← hRecEq h.sameFamily, hHeldNew, recheckOf_held]
      have hChecked : CheckedSource c₂ m' .Held :=
        ⟨(by intro h; cases h), (by intro h; cases h), (by rw [hLoc]; exact hResNew),
         (by rw [hLoc, hRem]; exact hSrcOrOth.imp id (fun hoth => ⟨hoth, rfl⟩))⟩
      exact ⟨{ o with check := .Held }, by rw [hM'E, hScH], hSp, hTos, hTtl, hDf,
        Or.inl ⟨rfl, hChecked, by rw [hLoc]; exact hNz, by rw [hLoc]; exact hMem⟩⟩
    · have hChkU := (checkOf_unchecked_iff_not_mem_hostAddressesOf hOk₂ hNz).mpr hMem
      have hNamed : namedSource m.local = true := by
        rcases h.accepted.origin with ⟨_, _, _, _, hZ⟩ | ⟨_, _, hTag, _, _, _⟩
        · rw [hZ] at hNz; cases hNz
        · exact hTag.2.1
      have hScW : sc' = .Withdrawn := by
        rw [← hRecEq h.sameFamily, hChkU]
        rcases hHW with hH | hW
        · simp [recheckOf, hNamed, hH]
        · simp [recheckOf, hNamed, hW]
      exact ⟨{ o with check := .Withdrawn }, by rw [hM'E, hScW], hSp, hTos, hTtl, hDf,
        Or.inr ⟨rfl, by rw [hLoc]; exact hNz, by rw [hLoc]; exact hMem, by rw [hLoc]; exact hChkU⟩⟩
  have hOut' : ∃ o' : Outbound,
      m'.entry = .Outbound o'.srcPort o'.check o'.tos o'.ttl o'.df ∧
      o'.srcPort.val = ps.request.srcPort ∧
      o'.tos.val = Udp.Host.sendTos ps.request.tos ∧
      o'.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl ∧
      Udp.Host.udpDfMode o'.df = ps.request.dfMode ∧
      (BootSource c₂ m' ps.request o'.check ∨
       RevokedSource c₂ m' ps.request o'.check ∨
       (o'.check = .Held ∧ CheckedSource c₂ m' .Held ∧
         (toAddress m'.local).zero = false ∧ toAddress m'.local ∈ hostAddressesOf c₂) ∨
       (o'.check = .Withdrawn ∧ (toAddress m'.local).zero = false ∧
         toAddress m'.local ∉ hostAddressesOf c₂ ∧
         UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs m'.local = .Unchecked)) := by
    rcases hKind with hbs | hrv | ⟨hH, _, hNz, _⟩ | ⟨hW, hNz, _, _⟩
    · have hEq : m'.entry = m.entry := by
        simp only [hMEnt, hbs.unspecified] at hEntRec; rw [hMEnt, hbs.unspecified]; exact hEntRec
      refine ⟨o, hEq.trans hMEnt, hSp, hTos, hTtl, hDf, Or.inl ?_⟩
      exact ⟨hbs.unspecified, hBoot.trans hbs.acquiring, by rw [hLoc]; exact hbs.v4,
        by rw [hLoc]; exact hbs.zero, by rw [hLoc, hRem]; exact hbs.boot_send, by rw [hLoc]; exact hbs.asked⟩
    · have hEq : m'.entry = m.entry := by
        simp only [hMEnt, hrv.revoked] at hEntRec; rw [hMEnt, hrv.revoked]; exact hEntRec
      refine ⟨o, hEq.trans hMEnt, hSp, hTos, hTtl, hDf, Or.inr (Or.inl ?_)⟩
      exact ⟨hrv.revoked, ⟨hrv.boot.unspecified, hBoot.trans hrv.boot.acquiring,
        by rw [hLoc]; exact hrv.boot.v4, by rw [hLoc]; exact hrv.boot.zero,
        by rw [hLoc, hRem]; exact hrv.boot.boot_send, by rw [hLoc]; exact hrv.boot.asked⟩⟩
    · obtain ⟨o', h1, h2, h3, h4, h5, h6⟩ := hOrdStep (Or.inl hH) hNz
      exact ⟨o', h1, h2, h3, h4, h5, Or.inr (Or.inr h6)⟩
    · obtain ⟨o', h1, h2, h3, h4, h5, h6⟩ := hOrdStep (Or.inr hW) hNz
      exact ⟨o', h1, h2, h3, h4, h5, Or.inr (Or.inr h6)⟩
  exact ⟨hOut', by rw [hRem]; exact h.destination, by rw [hPort]; exact h.dst_port,
    by rw [show octetsOf pay m' = octetsOf pay m by unfold octetsOf; rw [hOff, hLen]]; exact h.data,
    h.no_options, by rw [hLoc]; exact h.reported, by rw [hLen]; exact h.fits, hEnd,
    by rw [hLoc, hRem]; exact h.sameFamily, hAcc'⟩

end RetainedLiveBundleEntry

#print axioms flatMap_filterMap_perm_map
#print axioms kept_append_retained_events
#print axioms RetainedSendOf.of_sendOf
#print axioms RetainedSendOf.with_sizes
#print axioms RetainedSendOf.fits_family_iff
#print axioms RetainedSendOf.recheck

end StackGlue.Poll
