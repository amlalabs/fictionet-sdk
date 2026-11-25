import TcpLayerTopFrameObs

/-! # Each field of `RowMatchesInc` across a log step (`TcpLayerTopFrameLog`)

`Fld.log_frame`: a field holds for the same row against the record's log
after a step (`inc.appendOwn sfx`, call log `l'`) when it held before and
the step keeps every group of log observers the field reads
(`Fld.logReads`). Proved once per field.

Two fields need more than their own statement: `retrans_sync` reads the
retransmission observers at SND.UNA only while SND.UNA is outstanding, which
follows from `snd_sync` of the same match and the row's send bounds
(`RowBounds`, a conjunct of `RowsInv.slot_wf` for every live row);
`rcv_sync` reads the ACKs sent against RCV.NXT, which its own receive-state
conjunct ties to the row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The send bounds of a live row (`RowsInv.slot_wf`): ISS ≤ SND.UNA ≤ SND.MAX
and at most 2^30 + 2 octets in flight. -/
def RowBounds {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826

/-- SND.UNA is outstanding while SND.UNA < SND.MAX, within the window. -/
theorem outstanding_una_of (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    have hm : (UInt32.ofNat m).toNat = m % 4294967296 := by simp
    have hu : (UInt32.ofNat u).toNat = u % 4294967296 := by simp
    rw [UInt32.toNat_sub, hm, hu]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A field holds for the same row after a log step that keeps every group of
log observers it reads. -/
theorem Fld.log_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : RowBounds row)
    (hk : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx)
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
  cases f
  case in_names => exact (hk .names (by decide)) nm h
  case not_ended =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.1 h
  case not_awaiting_rst =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.1 h
  case not_pending_abort =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.2.1 h
  case no_abort_call =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.2.2.1 h
  case no_pending_obl =>
    have k := hk .obl (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k h
  case live_sync =>
    have k := hk .live (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.Kept, keptOf] at k kc
    dsimp only [Fld.holds, appendOwn_agreed, appendOwn_start] at h ⊢
    intro hft
    obtain ⟨h1, h2⟩ := h hft
    exact ⟨k.2.2.2.2 h1, fun hss => by rw [kc.2.1]; exact h2 hss⟩
  case path_room =>
    have k := hk .pathRoom (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k h
  case listen_sync =>
    have k := hk .listenLog (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact fun hst => k (boundToAddr row.bound) (UInt16.ofNat row.ends.local_port.val) (h hst)
  case ts_sync =>
    have kt := hk .ts (by decide)
    have kb := hk .bytesSent (by decide)
    simp only [Obs.Kept, keptOf] at kt kb
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hs
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hs
    refine ⟨fun hss => kt.1 (p1 hss), p2, p3, fun t => by simpa only [kb] using p4 t,
      by simpa only [kb] using p5, fun t ht => by simpa only [kb] using p6 t ht,
      fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, e1, e2, e3, e4⟩ := kt.2 tc' htc'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
    exact ⟨e1.trans q1, e2.trans q2, e3.trans q3, fun hv => q4 (by rw [← e4]; exact hv), q5, q6⟩
  case cong_sync => exact (hk .congF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case ecn_sync => exact (hk .ecnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case karn_sync => exact (hk .karnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case rcv_sync =>
    have kr := hk .rcv (by decide)
    have ks := hk .sentAcks (by decide)
    simp only [Obs.Kept, keptOf] at kr ks
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hss
    obtain ⟨rs, hrs, hn, hfd, hfn, hpf, hs1, hs2, hq⟩ := h hft hss
    have hok : SentAcksOk inc.agreed inc.proto row.recv.next.val row.recv.edge.val := by
      unfold SentAcksOk; exact ⟨hs1, hs2⟩
    have hok' := ks.2 row.recv.next.val row.recv.edge.val
      ⟨rs, hrs, hn⟩ hok
    unfold SentAcksOk at hok'
    obtain ⟨t1, t2⟩ := hok'
    exact ⟨rs, by rw [kr.1]; exact hrs, hn, hfd, hfn, by rw [kr.2.1]; exact hpf, t1, t2, hq⟩
  case retrans_sync =>
    have kst := hk .stall (by decide)
    have kp := hk .pfx (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.Kept, keptOf] at kst kp kc
    have hsnd := hm.snd_sync
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hlt
    obtain ⟨hb1, -, hb3⟩ := hb
    obtain ⟨si, su, sn, -⟩ := hsnd hft (by omega)
    have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
        (UInt32.ofNat row.send.una.val) = true :=
      outstanding_una_of _ _ _ (by rw [show proj (entries inc.log) = inc.proto from rfl, si]; rfl)
        su sn hlt hb3
    obtain ⟨e1, e2, e3⟩ := kst.2 _ hout
    obtain ⟨s, hs⟩ := kp
    obtain ⟨r1, r2, r3, r4⟩ := h hft hlt
    refine ⟨by rw [e1]; exact r1, r2, fun hw => by rw [e2]; exact r3 hw, fun hrad hrep => ?_⟩
    rw [kc.2.2.2.2.2.2.2.2.1] at hrep
    obtain ⟨k, t, hsame, hreach, hkt⟩ := r4 hrad hrep
    have hkl : k < (entries inc.log).length := hsame.1
    refine ⟨k, t, e3 k hsame, ?_, ?_⟩
    · rw [hs, List.take_append_of_le_length (Nat.le_of_lt hkl)]; exact hreach
    · rw [hs, List.getElem?_append_left hkl]; exact hkt
  all_goals
    simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Obs.Kept, keptOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true] at hk
    simpa only [Fld.holds, appendOwn_agreed, appendOwn_start, appendOwn_pair, hk] using h

end

end TcpLayerTopFrame
