import UdpLayer.Top.SendQueue
import StackProofs.Top.Glue.PollUdpRetainedMixedProvenance

/-! Live entry-level invariant (`RetainedSendOf`) and permutation/history
helpers for the snapshot-free retained UDP bundle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedLiveBundleEntry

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
  /-- The entry waits for the lookup its packet records. -/
  waits : EntryResolution m.wait_v6 ps.resolution

/-- Any `SendOf` entry with `RetainedAcceptedEntry` provenance satisfies
`RetainedSendOf` at the same configuration. -/
theorem RetainedSendOf.of_sendOf {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (hSend : SendOf c pay m ps.taken)
    (hAcc : RetainedAcceptedEntry c ports boots m ps) (waits : EntryResolution m.wait_v6 ps.resolution) :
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
    · obtain ⟨_, hSF⟩ := src_facts (hcs.held.imp id And.left) hcs.resolved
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
    hSend.reported, hSend.fits, hSend.ended, hFam, hAcc, waits⟩

/-- A queued send stands for the same request under other size limits and another number of rows. -/
theorem RetainedSendOf.with_sizes {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend} {z4 z6 : Usize} {slots : Nat}
    (h : RetainedSendOf c ports boots pay m ps) :
    RetainedSendOf { c with z4 := z4, z6 := z6, slotCount := slots } ports boots pay m ps := by
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  obtain ⟨fAcc, out, hw, hAl, hWire⟩ := h.accepted.accepted
  have hAcc' : RetainedAcceptedEntry { c with z4 := z4, z6 := z6, slotCount := slots } ports boots m ps :=
    ⟨h.accepted.reported,
     ⟨fAcc, out, hw, hAl, hWire.trans (sameWireSendFacts_of_sendFactsOf c { c with z4 := z4, z6 := z6, slotCount := slots }
       ports boots ports boots ps.request)⟩,
     by
       rcases h.accepted.origin with hB | ⟨o0, sc0, hTag, hNz, hGrp, hNE⟩
       · exact Or.inl hB
       · exact Or.inr ⟨o0, sc0, ⟨hTag.1, hTag.2.1, hTag.2.2.1, hTag.2.2.2⟩, hNz, hGrp, hNE⟩⟩
  refine ⟨⟨o, hEnt, hSp, hTos, hTtl, hDf, ?_⟩, h.destination, h.dst_port, h.data,
    h.no_options, h.reported, h.fits, h.ended, h.sameFamily, hAcc', h.waits⟩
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
    · obtain ⟨hResNew, hHeldNew, hSrcOrOth⟩ := hostAddress_source hOk₂ h.sameFamily hMem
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
    by rw [hLoc, hRem]; exact h.sameFamily, hAcc', by rw [hRest]; exact h.waits⟩

end RetainedLiveBundleEntry

/-- `RetainedSendOf` reads of an entry the datagram it stands for, and the lookup it waits for. -/
theorem RetainedSendOf.congr {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay pay' : List U8} {m m' : Meta}
    {ps : Udp.Host.PendingSend} {r : Udp.Host.SendResolution} (h : RetainedSendOf c ports boots pay m ps)
    (local_ : m'.local = m.local) (remote : m'.remote = m.remote) (port : m'.port = m.port) (len : m'.len = m.len)
    (entry : m'.entry = m.entry) (octets : octetsOf pay' m' = octetsOf pay m) (waits : EntryResolution m'.wait_v6 r) :
    RetainedSendOf c ports boots pay' m' { ps with resolution := r } := by
  obtain ⟨_, _, _, off, _, _, _⟩ := m
  obtain ⟨_, _, _, off', _, _, _⟩ := m'
  dsimp only at local_ remote port len entry
  subst local_ remote port len entry
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  refine
    { outbound := ⟨o, hEnt, hSp, hTos, hTtl, hDf, ?_⟩
      destination := h.destination
      dst_port := h.dst_port
      data := by rw [octets]; exact h.data
      no_options := h.no_options
      reported := h.reported
      fits := h.fits
      ended := h.ended
      sameFamily := h.sameFamily
      accepted := ⟨h.accepted.reported, h.accepted.accepted, h.accepted.origin⟩
      waits := waits }
  rcases hKind with hb | hr | ⟨hH, hc, hRest⟩ | hW
  · exact Or.inl ⟨hb.unspecified, hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩
  · exact Or.inr (Or.inl ⟨hr.revoked, ⟨hr.boot.unspecified, hr.boot.acquiring, hr.boot.v4,
      hr.boot.zero, hr.boot.boot_send, hr.boot.asked⟩⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨hH, ⟨hc.specified, hc.not_revoked, hc.resolved, hc.held⟩, hRest⟩))
  · exact Or.inr (Or.inr (Or.inr hW))

theorem RetainedSendOf.same {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay pay' : List U8} {m m' : Meta}
    {ps : Udp.Host.PendingSend} (h : RetainedSendOf c ports boots pay m ps)
    (same_ : UdpLayerTop.waitingOf pay' m' = UdpLayerTop.waitingOf pay m) : RetainedSendOf c ports boots pay' m' ps := by
  obtain ⟨local_, remote, port, len, entry, wait, octets⟩ := UdpLayerTop.Waiting.mk.inj same_
  exact h.congr local_ remote port len entry octets (wait ▸ h.waits)

/-- The entry waits for `wait`, and its packet says so. -/
theorem RetainedSendOf.waiting {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay : List U8} {m : Meta}
    {ps : Udp.Host.PendingSend} {wait : WaitV6} {r : Udp.Host.SendResolution} (h : RetainedSendOf c ports boots pay m ps)
    (waits : EntryResolution wait r) :
    RetainedSendOf c ports boots pay (UdpQueue.waitingFor wait m) { ps with resolution := r } :=
  h.congr rfl rfl rfl rfl rfl rfl waits

/-- The datagrams that waited stand for their packets still. -/
theorem RetainedSendOf.waited {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay pay' : List U8}
    {es waited : List Meta} {pending : List Udp.Host.PendingSend}
    (h : List.Forall₂ (RetainedSendOf c ports boots pay) es pending)
    (older : waited.map (UdpLayerTop.waitingOf pay') = es.map (UdpLayerTop.waitingOf pay)) :
    List.Forall₂ (RetainedSendOf c ports boots pay') waited pending :=
  UdpLayerTop.older_forall₂ (fun same_ sent => sent.same same_) older h

#print axioms flatMap_filterMap_perm_map
#print axioms RetainedSendOf.of_sendOf
#print axioms RetainedSendOf.with_sizes
#print axioms RetainedSendOf.fits_family_iff
#print axioms RetainedSendOf.recheck

end StackGlue.Poll
