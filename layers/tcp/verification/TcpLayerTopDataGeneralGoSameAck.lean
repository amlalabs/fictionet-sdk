import TcpLayerTopDataGeneralGoHost

/-! # The same-ACK slice with its open fields named (`TcpLayerTopDataGeneralGoSameAck`)

`TcpLayerTopDataGeneralGoHost.take_general_go_slice` proves the host step of
`Tcp.take_general` on an ESTABLISHED row whose segment acknowledges SND.UNA,
taking the `RowMatchesInc` fields it does not prove as one premise
(`hfields`). This module proves two of them from the translated code and
names each of the others as its own premise.

* `same_ack_retransmit`: on that slice the retransmission timer is the old
  row's, or the one `handle_ece` arms at now + RTO (RFC 3168 section 6.1.2),
  and a running timer is only extended. Read from
  `arrive_ack_with_sync_total_detail_spec` (the in-range ACK that
  acknowledges nothing new) and `go_slice_ack_view_with_retransmit` (the
  tail after the ACK check keeps the timer).
* `same_ack_retrans_timer_ge_lastSend`: `RowMatchesInc.retrans_timer_ge_lastSend`
  of the processed row. The arrival adds a `.received` entry, which
  `lastSend` skips, and SND.UNA and SND.MAX stay, so a timer the old row kept
  or extended still covers the last send. A timer that `handle_ece` arms
  from FAR is covered by the named premise `armed`, about the old row and
  old log only.
* `take_text_unack`, `arrive_text_unack`, `go_slice_unack`: the text stage
  counts at most one more segment not yet acknowledged (`text_taken` adds
  one, saturating), and the stages before it keep the count.
* `same_ack_ack_allowance_sync`: `RowMatchesInc.ack_allowance_sync` of the
  processed row. The log's ACK allowance after a processed arrival is one
  more than before, or one after an ACK was sent.
* `take_general_go_same_ack`: `take_general_go_slice` with
  `retrans_timer_ge_lastSend` (its witness narrowed to `armed`) and
  `ack_allowance_sync` proved, and the six remaining fields named one by
  one: `cong_sync`, `ecn_sync`, `owed_sync`, `alive_sync`, `retrans_sync`
  and `karn_sync`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAck

open TcpLayerTopDataGeneralGoHost
open TcpLayerSackInv (RunsInv)

/-- On the same-ACK slice (an ESTABLISHED row, a segment with ACK and
without RST, SYN or FIN, accepted, on a row with no FIN received, whose
processed row keeps SND.UNA) the retransmission timer of the processed row
is the old row's or `now + RTO` as `handle_ece` arms it, and a running timer
is only extended. -/
theorem same_ack_retransmit {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hsame : c'.send.una = c.send.una) :
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit =
        core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
    (c.timers.retransmit ≠ seq.FAR →
      c.timers.retransmit.val ≤ c'.timers.retransmit.val) := by
  obtain ⟨view, _, _, sameTimer, _, _, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, send, _⟩ := view
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, _, outside, inside, _, _, _, _, _, same, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have impossible := (outside (by omega)).1
    cases impossible
  obtain ⟨_, _, _, _, _, _, _, _, _, _, una, _⟩ := inside range
  have notAdvancing : ¬ c.send.una.val < ack.val := by
    intro advancing
    have moved : c2.send.una = ack := by rw [una]; simp only [advancing, ↓reduceIte]
    have kept : c2.send.una = c.send.una := by rw [← send]; exact hsame
    rw [kept] at moved
    rw [moved] at advancing
    exact Nat.lt_irrefl _ advancing
  have notFinWait : c.state ≠ .FinWait1 := by rw [hest]; intro h; cases h
  have notClosing : c.state ≠ .Closing := by rw [hest]; intro h; cases h
  have notLast : c.state ≠ .LastAck := by rw [hest]; intro h; cases h
  obtain ⟨_, _, _, timer, _⟩ := same notFinWait notClosing notLast range notAdvancing
  rw [sameTimer]
  exact timer

#print axioms same_ack_retransmit

/-- `RowMatchesInc.retrans_timer_ge_lastSend` of the row `c'` an arrival left
from `c`, for the record's new last log `inc'` with the arrival's
`.received` entry appended: `lastSend` skips that entry, SND.UNA and SND.MAX
stay, and the timer is kept, extended, or armed from FAR at `now + RTO`;
`armed` covers the last case. -/
theorem same_ack_retrans_timer_ge_lastSend {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hu : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (timer : (c'.timers.retransmit = c.timers.retransmit ∨
        c'.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
      (c.timers.retransmit ≠ seq.FAR →
        c.timers.retransmit.val ≤ c'.timers.retransmit.val))
    (armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    TcpLayerTopFrame.Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ running outstanding t0 r0 last
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial, hu] at last
  rw [hu, hmax] at outstanding
  by_cases far : c.timers.retransmit = seq.FAR
  · rcases timer.1 with kept | ece
    · exact absurd (kept.trans far) running
    · rw [ece]
      exact armed far outstanding t0 r0 last
  · have old := hm.retrans_timer_ge_lastSend hft far outstanding t0 r0 last
    have later : ((c.timers.retransmit.val : Nat) : Rat) ≤ ((c'.timers.retransmit.val : Nat) : Rat) := by
      exact_mod_cast timer.2 far
    exact le_trans old later

#print axioms same_ack_retrans_timer_ge_lastSend

/-- A received segment moves neither ISS nor SND.NXT of the log's send variables. -/
theorem sndState_snoc_rx_iss_nxt (a : Agreed) (p : List Event) (x : Rx) :
    (sndState a (p ++ [.received x])).iss = (sndState a p).iss ∧
      (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  rw [TcpLayerTopDataUserHelpers.sndState_snoc]
  unfold sndStep
  simp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- `RowMatchesInc.last_send_rto` after an ACK of SND.UNA: the arrival sends nothing,
takes no sample and leaves the RTO of the established log, ISS, SND.UNA and SND.NXT. -/
theorem same_ack_last_send_rto {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hest : established inc.agreed inc.proto = true)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una) :
    TcpLayerTopFrame.Fld.last_send_rto.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ _ y t0 r0 hout hls
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial] at hls
  rw [hentries, hagreed, TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest
    trivial]
  rw [hproto, hagreed] at hout
  obtain ⟨hiss, hnxt⟩ := sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have huna := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hak
  unfold outstanding at hout
  rw [hiss, hnxt, huna] at hout
  exact hm.last_send_rto hft hest y t0 r0 hout hls

#print axioms same_ack_last_send_rto

/-- `same_ack_last_send_rto` on the ESTABLISHED slice: the row's SYN is acknowledged, so the
log is established. -/
theorem same_ack_last_send_rto_slice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs : ReceiveState}
    {x : Rx} {m : RecvMore}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val) :
    TcpLayerTopFrame.Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsa : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases hne heq with h | h | h | h <;> rw [hest] at h <;> cases h
  have hest_old : established inc.agreed inc.proto = true := by
    have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, hs, decide_eq_true hsa]
    rfl
  exact same_ack_last_send_rto hmatch0 hft hentries hagreed hproto hest_old
    (by rw [env.snd_una]; exact hak)

#print axioms same_ack_last_send_rto_slice

section Unack

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGo (AckKeep AckKeep.refl hold_early_ack write_uncovered_ack
  join_early_held_ack note_urgent_ack reset_closed)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `take_text` counts at most one more segment not yet acknowledged
(`text_taken` adds one, saturating; its other steps keep the count) and keeps
the state. -/
theorem take_text_unack {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    c'.state = c.state ∧ c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, a2, _, _, a5⟩, _, _⟩ := hold_early_ack iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]
    exact ⟨a5, by rw [a2]; exact Nat.le_succ _⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
      exact ⟨rfl, Nat.le_succ _⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : AckKeep c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact AckKeep.refl _
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          obtain ⟨a, -⟩ := write_uncovered_ack iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : AckKeep c c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact a
            · exact TcpLayerTopDataGeneralGo.AckKeep.trans a
                (join_early_held_ack iR iM eR eM hc3).1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      obtain ⟨_, unack, _, _, hd, hun, -⟩ :=
        TcpLayerTopHandshakeSynRecvSpecs.text_taken_spec iR iM eR eM _
      rw [hd] at hc2
      obtain rfl := ok_inj hc2
      obtain ⟨_, k2, _, _, k5⟩ := h1
      refine ⟨k5, ?_⟩
      show unack.val ≤ _
      rw [hun, ← k2]
      have hmin := Nat.min_le_left (c1.recv.unacknowledged.val + 1) U8.max
      exact hmin

#print axioms take_text_unack

/-- `arrive_text` on an ESTABLISHED row and a segment without FIN that leaves
the row ESTABLISHED counts at most one more segment not yet acknowledged. -/
theorem arrive_text_unack {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : c.state = .Established)
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state = .Established) :
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, tt⟩, hsb, h⟩ := bind_ok_inv h
  rw [hst] at hsb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb)
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : AckKeep c c1 := by
    split at hc1
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, -⟩ := note_urgent_ack iR iM eR eM hc1
      exact ⟨a1, a2, a3, a4, a5.trans hst.symm⟩
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl, rfl, rfl, hst.symm⟩
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : c2.recv.unacknowledged.val ≤ c1.recv.unacknowledged.val + 1 ∧
      c2.state = c1.state := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        obtain ⟨t1, t2⟩ := take_text_unack iR iM eR eM hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨t2, t1⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨Nat.le_succ _, rfl⟩
    · split at hc2
      · obtain ⟨⟨b2, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨Nat.le_succ _, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨Nat.le_succ _, rfl⟩
  obtain ⟨bf, hbf, h⟩ := bind_ok_inv h
  rw [TcpLayerArrive.has_fin, hfinF] at hbf
  obtain rfl := ok_inj hbf
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc3
  obtain rfl := ok_inj hc3
  split at h
  · exfalso
    have hcl := reset_closed iR iM eR eM (by rw [h2.2, h1.2.2.2.2, hst]) h
    rw [hcl] at hst'; cases hst'
  · rw [← ok_inj h]
    rw [← h1.2.1]
    exact h2.1

#print axioms arrive_text_unack

end Unack

section SliceUnack

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)

/-- On the same-ACK slice the processed row counts at most one more segment not
yet acknowledged than the old row: the ACK check, `heard`, `note_timestamp`
and the ECN steps keep the receive side (`go_stage_rx`), and the text stage
adds at most one (`arrive_text_unack`). -/
theorem go_slice_unack {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = false := by rw [← hfl]; exact hfin
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -⟩ := hkeep
  obtain ⟨-, hclosed, hopen⟩ := htail hA
  have hst' : c'.state = .Established :=
    (go_slice_arm lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest
      hrfin hfin hverd hbytes).1
  by_cases hcl : c6.state = .Closed
  · rw [hclosed hcl, hcl] at hst'; cases hst'
  · obtain ⟨u, -, rfl⟩ := hopen hcl
    have h6st : c6.state = .Established := hst'
    have text := arrive_text_unack iR iM eR eM h5st hfin' hc6 h6st
    show c6.recv.unacknowledged.val ≤ _
    rw [← h5recv]
    exact text

#print axioms go_slice_unack

end SliceUnack

/-- `RowMatchesInc.ack_allowance_sync` of the row `c'` a processed arrival left
from `c`, for the record's new protocol log with the arrival's `.received`
appended: the log's ACK allowance grows by one (or restarts at one after an
ACK), so a row that counts at most one more unacknowledged segment stays
within it, and the allowance is positive. -/
theorem same_ack_ack_allowance_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hnss : c.state ≠ .SynSent)
    (hproto : inc'.proto = inc.proto ++ [.received x]) (hagreed : inc'.agreed = inc.agreed)
    (hact : x.d.action = .process)
    (hunack : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1) :
    TcpLayerTopFrame.Fld.ack_allowance_sync.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ _
  obtain ⟨old1, old2, -⟩ := hm.ack_allowance_sync hft hnss
  rw [hproto, hagreed, (TcpLayerTopDataProcBurstObs.ackAllowance_and_keepAlives_snoc_received
    inc.agreed inc.proto x hact).1]
  cases hz : (ackAllowance inc.agreed inc.proto).2
  · rw [hz] at old2
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, (fun h => by simp at h), (fun _ => Or.inl (by omega))⟩
  · have zero := old2 hz
    simp only [↓reduceIte]
    have zv : (0#u8).val = 0 := rfl
    rw [zero, zv] at hunack
    exact ⟨hunack, (fun h => by simp at h), (fun _ => Or.inl (by omega))⟩

#print axioms same_ack_ack_allowance_sync

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
open TcpLayerTopFrame (Fld) in
/-- `take_general_go_slice` with `RowMatchesInc.retrans_timer_ge_lastSend`
(`same_ack_retransmit`, `same_ack_retrans_timer_ge_lastSend`) and
`RowMatchesInc.ack_allowance_sync` (`go_slice_unack`,
`same_ack_ack_allowance_sync`) of the processed row proved, and each other
field it took in `hfields` named as its own premise:

* `hcong` (`cong_sync`): the duplicate-ACK count, recovery state and loss
  episode. A third duplicate ACK starts fast recovery in the row
  (`AckDuplicateOutcome`) but the log here has no reaction after the
  arrival (no `.lossDetected`, `.congestion`), so the premise holds only
  when the arrival starts no loss episode.
* `hecn` (`ecn_sync`): ECE handling; the log here has no `.cwndReduced`.
* `howed` (`owed_sync`): an owed ACK against the new RCV.NXT.
* `halive` (`alive_sync`): keep-alive count, last heard and the zero-window
  probe answer after the window update.
* `hretrans` (`retrans_sync`): the stall start, outstanding time, probe time
  and R1 advice after `zwp_acked` and `heard`.
* `hkarn` (`karn_sync`): the Karn marker, which a third duplicate ACK clears
  (`go_slice_third_duplicate_karn`) with no `.lossDetected` in this log.
* `hrtimer_armed`: a retransmission timer `handle_ece` arms from FAR covers
  the last send of SND.UNA (old row and old log only).

The other premises and the conclusion are `take_general_go_slice`'s. -/
theorem take_general_go_same_ack {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc [Entry.received x m])
    (hl' : l' = l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    -- the fields of the processed row this module does not prove, one by one
    (hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := [procEv (slotRecordId at_ c) inc.pair x m]
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  -- the slice's segment and the processed row's send side
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, sameUna, sameMax, -⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak
      hurg hce_back hbytes hdata samp hsamp
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes sameUna
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft hentries hagreed sameUna sameMax timer
      hrtimer_armed
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' :=
    same_ack_ack_allowance_sync hmatch0 hft (by rw [hest]; intro h; cases h) hproto hagreed
      (by rw [hx]; rfl) hunack
  have hlastrto : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' :=
    same_ack_last_send_rto_slice hRows hslot hest hmatch0 env hentries hagreed hproto
      (by rw [hx]; exact hak)
  -- the fields `take_general_go_slice` takes, from the named premises
  have hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    intro f
    by_cases hlr : f = .last_send_rto
    · subst hlr; intros; exact hlastrto
    cases f <;> intros <;>
      first
        | exact hcong | exact hecn | exact howed | exact halive | exact hallow
        | exact hretrans | exact hkarn | exact hrtimer | contradiction
  exact take_general_go_slice hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hdisc hce hrst hsyn hack hrfin hfin hverd hurg
    hak hce_back hnet m hlocal hret samp hsamp hfits hfresh hx hinc' hl' hb hfields

#print axioms take_general_go_same_ack

end TcpLayerTopDataGeneralGoSameAck
