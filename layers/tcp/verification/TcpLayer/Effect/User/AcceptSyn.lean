import FictionetLayerTcp
import Library

/-! # `Conn::accept_syn`, the one place proofs read it

`accept_syn` turns a listening row into SYN-RECEIVED for a SYN that arrived
(RFC 9293 section 3.10.7.2). The row takes the connection's ends, the
checksum base of its four-tuple (`pseudo_const` of the network plus both
ports) and the network's largest segment, owes a segment and is at `now`;
it starts sending (`start_sending`). IRS is one ISN cycle plus the SYN's
sequence number and RCV.NXT one past it; the row agrees the SYN's options
(`agree`) with the receive shift of its receive queue (`shift_for`), agrees
ECN only for a SYN with ECE and CWR set when ECN is enabled, takes the SYN's
window, enters SYN-RECEIVED, refreshes its cold mask (`refresh_cold_mask`),
offers its SYN window (`offer_syn_window`) and is marked changed.

`accept_syn_effect` states a run as `AcceptSynRun`. It is the only proof that
unfolds `user.Conn.accept_syn`. Read a run with
`cases (accept_syn_effect …).mp h with | accepted pseudoConst … offerSynWindow => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `start_sending` gets: the connection's ends, checksum base and
largest segment, owing a segment, at `now`. -/
def synRow (self : conn.Conn B E) (ends : conn.Ends) (baseSum : U64) (maxLen : Usize) (now : U64) :
    conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with ends, tx_base_sum := baseSum, tx_max_len := maxLen },
    owes := true,
    now }

/-- The row `agree` gets: IRS at `irs`, RCV.NXT, the window edge, the urgent
pointer, the last ACK sent and what the user consumed at `next`, no first
handoff and the default challenge limit. -/
def irsRow (started : conn.Conn B E) (irs next : U64) : conn.Conn B E :=
  { started with
    incarnation :=
      { started.incarnation with
        last_ack_sent := next,
        recv := { started.incarnation.recv with next, edge := next, irs, urgent := next },
        retrans := { started.incarnation.retrans with first_handoff := conn.FirstHandoff.None },
        challenge := conn.ChallengeLimit.DEFAULT,
        recv_cold := { started.incarnation.recv_cold with consumed := next } } }

/-- Whether ECN is enabled. -/
def synEcnEnabled : conn.Ecn → Bool
  | .Off => false
  | .On => true

/-- The options the SYN-RECEIVED row holds: ECN agreed when it is enabled and
the SYN carries ECE (`ece`) and CWR (`cwr`). -/
def synAgreed (agreed : conn.Conn B E) (ece cwr : Bool) : conn.Agreed :=
  if (synEcnEnabled agreed.incarnation.ecn.enabled && ece) && cwr then
    { agreed.incarnation.agreed with ecn := conn.Ecn.On }
  else agreed.incarnation.agreed

/-- The row `refresh_cold_mask` gets: in SYN-RECEIVED with the options `a`
and the SYN's `window` as the send window, its largest and SND.WL1 at IRS. -/
def synReceivedRow (agreed : conn.Conn B E) (a : conn.Agreed) (window : U64) : conn.Conn B E :=
  { agreed with
    incarnation :=
      { agreed.incarnation with
        state := conn.State.SynReceived,
        agreed := a,
        send :=
          { agreed.incarnation.send with
            window, wl1 := agreed.incarnation.recv.irs, max_window := window } } }

/-- What a run of `accept_syn` answered: the one outcome, with the calls it made. -/
inductive AcceptSynRun (self : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) : conn.Conn B E → Prop
  | accepted {pseudo withLocal baseSum irs next : U64} {maxLen cap : Usize} {shift : U8}
      {started agreedRow refreshed offered : conn.Conn B E} {eceBit cwrBit : Bool}
      (pseudoConst : fictionet_proto_tcp.segment.pseudo_const ends.network = ok pseudo)
      (addLocal : pseudo + core.convert.num.FromU64U16.from ends.local_port = ok withLocal)
      (addRemote : withLocal + core.convert.num.FromU64U16.from ends.remote_port = ok baseSum)
      (maxSegmentLen : fictionet_proto_tcp.segment.max_segment_len ends.network = ok maxLen)
      (startSending : user.Conn.start_sending iR iM eR eM (synRow self ends baseSum maxLen now) = ok started)
      (capacity : ring.Ring.capacity iR iM started.recv_buffer = ok cap)
      (shiftFor : output.shift_for cap = ok shift)
      (addIrs : seq.CYCLE + core.convert.num.FromU64U32.from seg.seq = ok irs)
      (addNext : irs + 1#u64 = ok next)
      (agree : arrive.Conn.agree iR iM eR eM (irsRow started irs next) mss window_scale seg.stamps
        sack_permitted shift = ok agreedRow)
      (ece : arrive.has seg.flags arrive.ECE = ok eceBit)
      (cwr : arrive.has seg.flags arrive.CWR = ok cwrBit)
      (refreshColdMask : conn.Conn.refresh_cold_mask iR iM eR eM
        (synReceivedRow agreedRow (synAgreed agreedRow eceBit cwrBit)
          (core.convert.num.FromU64U16.from seg.window)) = ok refreshed)
      (offerSynWindow : arrive.Conn.offer_syn_window iR iM eR eM refreshed = ok offered) :
      AcceptSynRun self mss window_scale sack_permitted seg ends now { offered with changed := true }

theorem accept_syn_eq (row : conn.Conn B E) (mss : Option U16) (scaling : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    user.Conn.accept_syn iR iM eR eM row mss scaling sack seg ends now =
      (do
        let pseudo ← fictionet_proto_tcp.segment.pseudo_const ends.network
        let localPort ← lift (core.convert.num.FromU64U16.from ends.local_port)
        let withLocal ← pseudo + localPort
        let remote ← lift (core.convert.num.FromU64U16.from ends.remote_port)
        let baseSum ← withLocal + remote
        let maxLen ← fictionet_proto_tcp.segment.max_segment_len ends.network
        let started ← user.Conn.start_sending iR iM eR eM (synRow row ends baseSum maxLen now)
        let cap ← ring.Ring.capacity iR iM started.recv_buffer
        let shift ← output.shift_for cap
        let seqno ← lift (core.convert.num.FromU64U32.from seg.seq)
        let irs ← seq.CYCLE + seqno
        let next ← irs + 1#u64
        let agreed ← arrive.Conn.agree iR iM eR eM (irsRow started irs next)
          mss scaling seg.stamps sack shift
        let ecn ← match agreed.incarnation.ecn.enabled with
          | .Off => ok false
          | .On => ok true
        let ece ← arrive.has seg.flags arrive.ECE
        let cwr ← arrive.has seg.flags arrive.CWR
        let terms ← if (ecn && ece) && cwr then ok { agreed.incarnation.agreed with ecn := .On }
          else ok agreed.incarnation.agreed
        let window ← lift (core.convert.num.FromU64U16.from seg.window)
        let refreshed ← conn.Conn.refresh_cold_mask iR iM eR eM
          (synReceivedRow agreed terms window)
        let offered ← arrive.Conn.offer_syn_window iR iM eR eM refreshed
        ok { offered with changed := true }) := by
  simp only [user.Conn.accept_syn, synRow, irsRow, synReceivedRow, lift, bind_ok]; rfl

theorem accept_syn_to_run {self r : conn.Conn B E} {mss : Option U16} {window_scale : Option U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (h : user.Conn.accept_syn iR iM eR eM self mss window_scale sack_permitted seg ends now = ok r) :
    AcceptSynRun iR iM eR eM self mss window_scale sack_permitted seg ends now r := by
  rw [accept_syn_eq] at h
  simp only [lift, bind_ok] at h
  obtain ⟨pseudo, pseudoConst, h⟩ := bind_ok_inv h
  obtain ⟨withLocal, addLocal, h⟩ := bind_ok_inv h
  obtain ⟨baseSum, addRemote, h⟩ := bind_ok_inv h
  obtain ⟨maxLen, maxSegmentLen, h⟩ := bind_ok_inv h
  obtain ⟨started, startSending, h⟩ := bind_ok_inv h
  obtain ⟨cap, capacity, h⟩ := bind_ok_inv h
  obtain ⟨shift, shiftFor, h⟩ := bind_ok_inv h
  obtain ⟨irs, addIrs, h⟩ := bind_ok_inv h
  obtain ⟨next, addNext, h⟩ := bind_ok_inv h
  obtain ⟨agreedRow, agree, h⟩ := bind_ok_inv h
  obtain ⟨on, hon, h⟩ := bind_ok_inv h
  have hon' : on = synEcnEnabled agreedRow.incarnation.ecn.enabled := by
    revert hon
    cases agreedRow.incarnation.ecn.enabled <;> intro hon <;> exact (Library.ok_inj hon).symm
  subst hon'
  obtain ⟨eceBit, ece, h⟩ := bind_ok_inv h
  obtain ⟨cwrBit, cwr, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  have ha' : (ok (synAgreed agreedRow eceBit cwrBit) : Result conn.Agreed) = ok a :=
    (apply_ite ok _ _ _).trans ha
  cases Library.ok_inj ha'
  obtain ⟨refreshed, refreshColdMask, h⟩ := bind_ok_inv h
  obtain ⟨offered, offerSynWindow, h⟩ := bind_ok_inv h
  cases Library.ok_inj h
  exact .accepted pseudoConst addLocal addRemote maxSegmentLen startSending capacity shiftFor addIrs addNext
    agree ece cwr refreshColdMask offerSynWindow

theorem accept_syn_of_run {self r : conn.Conn B E} {mss : Option U16} {window_scale : Option U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : AcceptSynRun iR iM eR eM self mss window_scale sack_permitted seg ends now r) :
    user.Conn.accept_syn iR iM eR eM self mss window_scale sack_permitted seg ends now = ok r := by
  rw [accept_syn_eq]
  cases run with
  | accepted pseudoConst addLocal addRemote maxSegmentLen startSending capacity shiftFor addIrs addNext
      agree ece cwr refreshColdMask offerSynWindow =>
    simp only [lift, bind_ok, pseudoConst, addLocal, addRemote, maxSegmentLen, startSending, capacity,
      shiftFor, addIrs, addNext, agree, ece, cwr]
    rename_i agreedRow _ _ eceBit cwrBit
    cases hE : agreedRow.incarnation.ecn.enabled <;> cases eceBit <;> cases cwrBit <;>
      simp_all [synReceivedRow, synAgreed, synEcnEnabled]

/-- `accept_syn`, stated once: a run answers `r` exactly when `AcceptSynRun` says so. -/
theorem accept_syn_effect (self : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (r : conn.Conn B E) :
    user.Conn.accept_syn iR iM eR eM self mss window_scale sack_permitted seg ends now = ok r ↔
      AcceptSynRun iR iM eR eM self mss window_scale sack_permitted seg ends now r :=
  ⟨accept_syn_to_run iR iM eR eM, accept_syn_of_run iR iM eR eM⟩

end TcpEffect
