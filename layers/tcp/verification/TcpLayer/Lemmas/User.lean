import FictionetLayerTcp
import TcpProtoSpec.Endpoint
import TcpLayer.Lemmas.Scoreboard
import Sockets.Spec.Core

/-! # The user's calls on a row, against `rfc/sockets` and `rfc/tcp`

A socket of `net` is one row of the TCP layer, and its calls are the row's:
OPEN, SEND, RECEIVE, CLOSE and ABORT (RFC 9293 sections 3.10.1 to 3.10.5).
Whether a call is refused, and with which of the RFC's errors, is decided
by one function of the row per call (`user.rs`: `send_refusal`,
`close_refusal`, `abort_refusal`, `open_passive_refusal`,
`open_active_refusal`); the call then carries out what it does not refuse.

* `calls_sockets`: for a connection the user holds (the row is neither
  CLOSED nor LISTEN), SEND, CLOSE and ABORT are refused exactly where
  `rfc/sockets`' `afterCommand` answers "error: connection closing" (SEND
  and CLOSE after CLOSE) and never otherwise, the row's side of writing
  read off its FIN (`Writing.open` before CLOSE, `Writing.finished` after).
* `calls_rfc`: each refusal of SEND, CLOSE, ABORT, a passive OPEN and an
  active OPEN is one `rfc/tcp`'s `RefusedOk` allows (RFC 9293 section 3.10,
  and MUST-46 for the active OPEN): appended to an endpoint log the RFC
  allows, the log is still allowed. The row is read against the log: in
  CLOSED the log has no live connection, in LISTEN it is listening, else it
  holds a live connection, not listening, whose CLOSE was called exactly
  when the row's FIN is queued or sent; the active OPEN's addresses are the
  log's network. Two facts of the row's own reachable states are assumed:
  a FIN queued or sent means a connection the user holds, and the states
  after this end's FIN have it.
* `send_after_close_rfc`: a SEND the row takes is one `rfc/tcp`'s
  `SendAfterCloseOk` allows: no CLOSE came before it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerUser

/-! ## Logs with one more entry -/

theorem prefixesAux_snoc {α : Type} (acc l : List α) (x : α) :
    TcpProtoSpec.prefixesAux acc (l ++ [x]) = TcpProtoSpec.prefixesAux acc l ++ [(acc ++ l, x)] := by
  induction l generalizing acc with
  | nil => simp [TcpProtoSpec.prefixesAux]
  | cons e r ih => simp [TcpProtoSpec.prefixesAux, ih, List.append_assoc]

theorem prefixes_snoc {α : Type} (l : List α) (x : α) :
    TcpProtoSpec.prefixes (l ++ [x]) = TcpProtoSpec.prefixes l ++ [(l, x)] := by
  simp [TcpProtoSpec.prefixes, prefixesAux_snoc]

/-- A property of every prefix of a log with one more entry: of every
prefix of the log, and of the log with the new entry. -/
theorem forall_snoc {α : Type} {P : List α × α → Prop} (l : List α) (x : α) :
    (∀ pe ∈ TcpProtoSpec.prefixes (l ++ [x]), P pe) ↔
      (∀ pe ∈ TcpProtoSpec.prefixes l, P pe) ∧ P (l, x) := by
  rw [prefixes_snoc]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun pe hpe => h pe (Or.inl hpe), h (l, x) (Or.inr rfl)⟩
  · rintro ⟨h, hx⟩ pe (hpe | hpe)
    · exact h pe hpe
    · subst hpe; exact hx

/-! ## The calls against `rfc/sockets` -/

/-- RFC 9293 section 3.10.2 and 3.10.4 as `rfc/sockets` states them
(`Sockets.afterCommand`): for a connection the user holds, SEND and CLOSE
are refused, with "error: connection closing", exactly when `afterCommand`
answers `none` (a SEND or CLOSE after CLOSE), and ABORT never. The row's
side of writing is its FIN: none queued is `Writing.open`, queued or sent
is `Writing.finished` (CLOSE was called). -/
theorem calls_sockets {B E : Type} (c : conn.Conn B E) (n : Nat)
    (held : c.incarnation.state ≠ conn.State.Closed ∧ c.incarnation.state ≠ conn.State.Listen)
    (afterFin : c.incarnation.state = conn.State.FinWait1 ∨ c.incarnation.state = conn.State.FinWait2 ∨
      c.incarnation.state = conn.State.Closing ∨ c.incarnation.state = conn.State.LastAck ∨
      c.incarnation.state = conn.State.TimeWait → c.incarnation.send.fin ≠ conn.Fin.None) :
    user.Conn.send_refusal c =
        ok (match Sockets.afterCommand (match c.incarnation.send.fin with
              | conn.Fin.None => Sockets.Writing.«open»
              | _ => Sockets.Writing.finished) (ByteStream.Many.Call.send n ()) with
          | some _ => none
          | none => some user.CallError.ConnectionClosing) ∧
    user.Conn.close_refusal c =
        ok (match Sockets.afterCommand (match c.incarnation.send.fin with
              | conn.Fin.None => Sockets.Writing.«open»
              | _ => Sockets.Writing.finished) (ByteStream.Many.Call.close : ByteStream.Many.Call Unit) with
          | some _ => none
          | none => some user.CallError.ConnectionClosing) ∧
    user.Conn.abort_refusal c =
        ok (match Sockets.afterCommand (match c.incarnation.send.fin with
              | conn.Fin.None => Sockets.Writing.«open»
              | _ => Sockets.Writing.finished) (ByteStream.Many.Call.abort : ByteStream.Many.Call Unit) with
          | some _ => none
          | none => some user.CallError.ConnectionDoesNotExist) := by
  obtain ⟨h1, h2⟩ := held
  cases hs : c.state <;> cases hf : c.send.fin <;>
    simp_all [user.Conn.send_refusal, user.Conn.close_refusal, user.Conn.abort_refusal,
      Sockets.afterCommand]

/-! ## The calls against `rfc/tcp` -/

/-- The live connection of an endpoint log: OPENed (or reopened from
TIME-WAIT) and not ended (`TcpProtoSpec.connectionLive`). -/
local notation "LIVE " a:max tr:max =>
  (TcpProtoSpec.connectionLive a tr = true)

/-- The RFC's error for the row's. -/
local notation "RFCERR " e:max =>
  (match e with
    | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
    | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
    | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
    | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
    | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
    | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
    | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists :
      TcpProtoSpec.CallError)

/-- The refusals of SEND: closing on a live connection, does-not-exist with
none, remote-socket-unspecified while listening. -/
theorem send_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.send_refusal c = ok (some e))
    (afterFin : c.state = conn.State.FinWait1 ∨ c.state = conn.State.FinWait2 ∨
      c.state = conn.State.Closing ∨ c.state = conn.State.LastAck ∨
      c.state = conn.State.TimeWait → c.send.fin ≠ conn.Fin.None) :
    (e = .ConnectionClosing ∧ c.send.fin ≠ conn.Fin.None) ∨
    (e = .ConnectionDoesNotExist ∧ c.state = conn.State.Closed) ∨
    (e = .RemoteSocketUnspecified ∧ c.state = conn.State.Listen) := by
  cases hf : c.send.fin
  · cases hs : c.state <;> simp_all [user.Conn.send_refusal]
  · simp_all [user.Conn.send_refusal]
  · simp_all [user.Conn.send_refusal]

theorem close_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.close_refusal c = ok (some e))
    (afterFin : c.state = conn.State.FinWait1 ∨ c.state = conn.State.FinWait2 ∨
      c.state = conn.State.Closing ∨ c.state = conn.State.LastAck ∨
      c.state = conn.State.TimeWait → c.send.fin ≠ conn.Fin.None) :
    (e = .ConnectionClosing ∧ c.send.fin ≠ conn.Fin.None) ∨
    (e = .ConnectionDoesNotExist ∧ c.state = conn.State.Closed) := by
  cases hf : c.send.fin
  · cases hs : c.state <;> simp_all [user.Conn.close_refusal]
  · simp_all [user.Conn.close_refusal]
  · simp_all [user.Conn.close_refusal]

theorem abort_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.abort_refusal c = ok (some e)) :
    e = .ConnectionDoesNotExist ∧ c.state = conn.State.Closed := by
  cases hs : c.state <;> simp_all [user.Conn.abort_refusal]

theorem open_passive_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.open_passive_refusal c = ok (some e)) :
    (e = .RemoteSocketUnspecified ∧ c.state = conn.State.Listen) ∨
    (e = .ConnectionAlreadyExists ∧ c.state ≠ conn.State.Closed ∧ c.state ≠ conn.State.Listen) := by
  cases hs : c.state <;> simp_all [user.Conn.open_passive_refusal]

/-- RFC 9293 section 3.10 as `rfc/tcp` states it (`RefusedOk`): every
refusal of SEND, CLOSE, ABORT and a passive OPEN is one the RFC allows,
given an endpoint log the row reads as (see the module's notes). -/
theorem calls_rfc {B E M : Type} (c : conn.Conn B E) (net : TcpProtoSpec.Network)
    (a : TcpProtoSpec.Agreed) (tr : List (TcpProtoSpec.Entry M)) (t : Nat)
    (prior : TcpProtoSpec.RefusedOk net a tr)
    (closedR : c.incarnation.state = conn.State.Closed → ¬ LIVE a tr)
    (listenR : c.incarnation.state = conn.State.Listen → TcpProtoSpec.listening tr = true)
    (heldR : c.incarnation.state ≠ conn.State.Closed → c.incarnation.state ≠ conn.State.Listen →
      LIVE a tr ∧ TcpProtoSpec.listening tr = false)
    (finR : c.incarnation.send.fin ≠ conn.Fin.None → List.any tr TcpProtoSpec.Entry.closeCall = true)
    (finHeld : c.incarnation.send.fin ≠ conn.Fin.None →
      c.incarnation.state ≠ conn.State.Closed ∧ c.incarnation.state ≠ conn.State.Listen)
    (afterFin : c.incarnation.state = conn.State.FinWait1 ∨ c.incarnation.state = conn.State.FinWait2 ∨
      c.incarnation.state = conn.State.Closing ∨ c.incarnation.state = conn.State.LastAck ∨
      c.incarnation.state = conn.State.TimeWait → c.incarnation.send.fin ≠ conn.Fin.None)
    (data : TcpProtoSpec.Bytes) (localAddress : Option AddressesRoutes.Address) :
    (∀ e, user.Conn.send_refusal c = ok (some e) → TcpProtoSpec.RefusedOk net a
      (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.send data false true) (RFCERR e)])) ∧
    (∀ e, user.Conn.close_refusal c = ok (some e) → TcpProtoSpec.RefusedOk net a
      (tr ++ [TcpProtoSpec.Entry.refused t TcpProtoSpec.UserCall.close (RFCERR e)])) ∧
    (∀ e, user.Conn.abort_refusal c = ok (some e) → TcpProtoSpec.RefusedOk net a
      (tr ++ [TcpProtoSpec.Entry.refused t TcpProtoSpec.UserCall.abort (RFCERR e)])) ∧
    (∀ e, user.Conn.open_passive_refusal c = ok (some e) → TcpProtoSpec.RefusedOk net a
      (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openPassive localAddress) (RFCERR e)])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e h
    unfold TcpProtoSpec.RefusedOk
    rw [forall_snoc]
    refine ⟨prior, ?_⟩
    rcases send_refusals c e h afterFin with ⟨rfl, hf⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · have hh := finHeld hf
      exact ⟨heldR hh.1 hh.2 |>.1, finR hf⟩
    · exact closedR hs
    · exact listenR hs
  · intro e h
    unfold TcpProtoSpec.RefusedOk
    rw [forall_snoc]
    refine ⟨prior, ?_⟩
    rcases close_refusals c e h afterFin with ⟨rfl, hf⟩ | ⟨rfl, hs⟩
    · have hh := finHeld hf
      exact ⟨heldR hh.1 hh.2 |>.1, finR hf⟩
    · exact closedR hs
  · intro e h
    unfold TcpProtoSpec.RefusedOk
    rw [forall_snoc]
    refine ⟨prior, ?_⟩
    obtain ⟨rfl, hs⟩ := abort_refusals c e h
    exact closedR hs
  · intro e h
    unfold TcpProtoSpec.RefusedOk
    rw [forall_snoc]
    refine ⟨prior, ?_⟩
    rcases open_passive_refusals c e h with ⟨rfl, hs⟩ | ⟨rfl, h1, h2⟩
    · exact listenR hs
    · exact heldR h1 h2

/-- RFC 9293 section 3.9.1.4 and 3.10.2 as `rfc/tcp` states them
(`SendAfterCloseOk`): a SEND the row takes comes after no CLOSE. -/
theorem send_after_close_rfc {B E M : Type} (c : conn.Conn B E)
    (tr : List (TcpProtoSpec.Entry M)) (t : Nat) (data : TcpProtoSpec.Bytes)
    (prior : TcpProtoSpec.SendAfterCloseOk tr)
    (closeR : List.any tr TcpProtoSpec.Entry.closeCall = true → c.incarnation.send.fin ≠ conn.Fin.None) :
    user.Conn.send_refusal c = ok none →
      TcpProtoSpec.SendAfterCloseOk (tr ++ [TcpProtoSpec.Entry.user t (TcpProtoSpec.UserCall.send data false true)]) := by
  intro h
  unfold TcpProtoSpec.SendAfterCloseOk
  rw [forall_snoc]
  refine ⟨prior, ?_⟩
  have hf : c.send.fin = conn.Fin.None := by
    cases hf : c.send.fin <;> simp_all [user.Conn.send_refusal]
  simp only
  cases hc : List.any tr TcpProtoSpec.Entry.closeCall
  · rfl
  · exact absurd hf (closeR hc)

/-! ## The active OPEN and MUST-46 -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The row's test of a broadcast or multicast remote is `rfc/tcp`'s
`Network.remoteGroup` of the same addresses. -/
theorem invalid_remote_eq (n : fictionet_proto_tcp.segment.Network) :
    user.invalid_remote n = ok (match n with
      | .V4 s d => TcpProtoSpec.Network.remoteGroup (.ipv4 s.bv d.bv)
      | .V6 s d => TcpProtoSpec.Network.remoteGroup (.ipv6 s.bv d.bv)) := by
  cases n with
  | V4 s d =>
    have hd : d.bv.toNat = d.val := rfl
    have hb : d.val < 2 ^ 32 := by scalar_tac
    simp only [user.invalid_remote, TcpProtoSpec.Network.remoteGroup, hd, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv,
      UScalar.lt_equiv, UScalar.eq_equiv]
    have c1 : (3758096384#u32 : U32).val = 3758096384 := rfl
    have c2 : (4026531840#u32 : U32).val = 4026531840 := rfl
    have c3 : (4294967295#u32 : U32).val = 4294967295 := rfl
    simp only [c1, c2, c3]
  | V6 s d =>
    have hd : d.bv.toNat = d.val := rfl
    have hb : d.val < 2 ^ 128 := by scalar_tac
    simp only [user.invalid_remote, TcpProtoSpec.Network.remoteGroup, hd, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, UScalar.le_equiv]
    have c1 : (338953138925153547590470800371487866880#u128 : U128).val =
        338953138925153547590470800371487866880 := rfl
    rw [c1]
    omega

/-- The refusals of an active OPEN to a specified remote whose MUST-46 test
answers `g`. -/
theorem open_active_refusals {B E : Type} (c : conn.Conn B E) (ends : conn.Ends) (e : user.CallError)
    (g : Bool) (hu : user.unspecified_remote ends.network = ok false)
    (hg : user.invalid_remote ends.network = ok g) (port : ends.remote_port ≠ 0#u16)
    (h : user.Conn.open_active_refusal c ends = ok (some e)) :
    (e = .ConnectionAlreadyExists ∧ c.state ≠ conn.State.Closed ∧ c.state ≠ conn.State.Listen) ∨
    (e = .InvalidRemote ∧ g = true) := by
  cases g <;> cases hs : c.state <;> simp_all [user.Conn.open_active_refusal]

theorem open_active_rejects {B E : Type} (c : conn.Conn B E) (ends : conn.Ends)
    (hu : user.unspecified_remote ends.network = ok false)
    (hg : user.invalid_remote ends.network = ok true) (port : ends.remote_port ≠ 0#u16)
    (hs : c.state = conn.State.Closed ∨ c.state = conn.State.Listen) :
    user.Conn.open_active_refusal c ends = ok (some user.CallError.InvalidRemote) := by
  rcases hs with hs | hs <;> simp_all [user.Conn.open_active_refusal]

/-- RFC 9293 sections 3.9.1.1 and 3.10.1 as `rfc/tcp` states them: an
active OPEN to a specified remote (`rfc/tcp`'s OPEN names its remote) is
refused only as the RFC allows: "error: connection already exists" on a
live connection not listening, and MUST-46's rejection where the remote is
a multicast or limited broadcast address (`Network.remoteGroup`); and it
is refused so wherever the remote is one ("MUST reject"). The log's
network is the OPEN's addresses. -/
theorem open_active_rfc {B E M : Type} (c : conn.Conn B E) (net : TcpProtoSpec.Network)
    (a : TcpProtoSpec.Agreed) (tr : List (TcpProtoSpec.Entry M)) (t : Nat)
    (localAddress : Option AddressesRoutes.Address)
    (ends : conn.Ends)
    (prior : TcpProtoSpec.RefusedOk net a tr)
    (heldR : c.incarnation.state ≠ conn.State.Closed → c.incarnation.state ≠ conn.State.Listen →
      LIVE a tr ∧ TcpProtoSpec.listening tr = false)
    (port : ends.remote_port ≠ 0#u16)
    (remote : match ends.network with
      | .V4 _ d => d ≠ 0#u32
      | .V6 _ d => d ≠ 0#u128)
    (addresses : net = match ends.network with
      | .V4 s d => TcpProtoSpec.Network.ipv4 s.bv d.bv
      | .V6 s d => TcpProtoSpec.Network.ipv6 s.bv d.bv) :
    (∀ e, user.Conn.open_active_refusal c ends = ok (some e) → TcpProtoSpec.RefusedOk net a
      (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openActive localAddress false none)
        (RFCERR e)])) ∧
    ((c.incarnation.state = conn.State.Closed ∨ c.incarnation.state = conn.State.Listen) → net.remoteGroup = true →
      user.Conn.open_active_refusal c ends = ok (some user.CallError.InvalidRemote)) := by
  have hu : user.unspecified_remote ends.network = ok false := by
    cases hn : ends.network <;> simp_all [user.unspecified_remote]
  have hi := invalid_remote_eq ends.network
  have hg : user.invalid_remote ends.network = ok net.remoteGroup := by
    rw [hi, addresses]; cases ends.network <;> rfl
  refine ⟨?_, ?_⟩
  · intro e h
    unfold TcpProtoSpec.RefusedOk
    rw [forall_snoc]
    refine ⟨prior, ?_⟩
    have hcases := open_active_refusals c ends e _ hu hg port h
    rcases hcases with ⟨rfl, h1, h2⟩ | ⟨rfl, hrg⟩
    · exact heldR h1 h2
    · exact Or.inr (by simp [TcpProtoSpec.Network.remoteInvalid, hrg])
  · intro hs hgrp
    rw [hgrp] at hg
    exact open_active_rejects c ends hu hg port hs

/-- The Timestamp offer for the current active SYN, as read by retransmission
and negotiation. A later user request lives in the separate future setting. -/
def connSynTimestampOffer {B E : Type} (row : conn.Conn B E) : Bool :=
  match row.send_cold.active_ts_offer with
  | .Current => row.offer_timestamps
  | .Off => false
  | .On => true

theorem syn_timestamp_offer_readback {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.syn_timestamp_offer br bm er em row = ok (connSynTimestampOffer row) := by
  unfold conn.Conn.syn_timestamp_offer connSynTimestampOffer
  cases row.send_cold.active_ts_offer <;> rfl

def connSynOfferUnsettled {B E : Type} (row : conn.Conn B E) : Bool :=
  match row.state with
  | .SynSent => decide (row.send.iss < row.send.max)
  | .SynReceived => match row.send_cold.crossing with
    | .Settled => false
    | .Awaited | .Arrived => true
  | _ => false

theorem connSynOfferUnsettled_iff {B E : Type} (row : conn.Conn B E) :
    connSynOfferUnsettled row = true ↔
      (row.state = .SynSent ∧ row.send.iss < row.send.max) ∨
      (row.state = .SynReceived ∧ row.send_cold.crossing ≠ .Settled) := by
  unfold connSynOfferUnsettled
  cases row.state <;> simp
  cases row.send_cold.crossing <;> simp

theorem syn_offer_unsettled_readback {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.syn_offer_unsettled br bm er em row =
      ok (connSynOfferUnsettled row) := by
  unfold conn.Conn.syn_offer_unsettled connSynOfferUnsettled
  simp only [conn.Conn.state, conn.Conn.send, conn.Conn.send_cold]
  cases row.incarnation.state <;> first | rfl | (cases row.incarnation.send_cold.crossing <;> simp [bind_ok])

/-- Setting the future offer saves the already-emitted active SYN's offer
at the first later setting call. The current agreement and other row
fields are preserved. -/
theorem set_timestamps_readback {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (on : Bool) :
    conn.Conn.set_timestamps br bm er em row on =
      ok { row with
        settings := { row.settings with offer_timestamps := on }
        incarnation := { row.incarnation with
          send_cold := { row.send_cold with
            active_ts_offer :=
              let pinned := match row.send_cold.active_ts_offer with
                | .Current => if row.offer_timestamps then .On else .Off
                | .Off => .Off
                | .On => .On
              if connSynOfferUnsettled row then pinned else row.send_cold.active_ts_offer } } } := by
  unfold conn.Conn.set_timestamps
  rw [syn_offer_unsettled_readback]
  by_cases h : connSynOfferUnsettled row = true
  · simp only [bind_ok, ite_eq_left h, conn.Conn.send_cold, conn.Conn.offer_timestamps]
    cases row.incarnation.send_cold.active_ts_offer <;> simp [bind_ok, uncurry_apply_pair]
    split <;> rfl
  · simp only [bind_ok, ite_eq_right h]

theorem set_timestamps_preserves_unsettled_syn_offer {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (on : Bool)
    (hOpen : connSynOfferUnsettled row = true)
    (hSet : conn.Conn.set_timestamps br bm er em row on = ok row') :
    conn.Conn.syn_timestamp_offer br bm er em row' =
      conn.Conn.syn_timestamp_offer br bm er em row := by
  simp only [set_timestamps_readback, ite_eq_left hOpen, ok.injEq] at hSet
  subst row'
  simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, conn.Conn.syn_timestamp_offer]
  cases row.incarnation.send_cold.active_ts_offer
  · by_cases h : row.settings.offer_timestamps = true <;> simp [h]
  · rfl
  · rfl

/-- A setting made after the active SYN was physically sent cannot change
the Timestamp option of its retry or the offer read by negotiation. -/
theorem set_timestamps_preserves_sent_syn_offer {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (on : Bool)
    (hState : row.state = .SynSent) (hSent : row.send.iss < row.send.max)
    (hSet : conn.Conn.set_timestamps br bm er em row on = ok row') :
    conn.Conn.syn_timestamp_offer br bm er em row' =
      conn.Conn.syn_timestamp_offer br bm er em row := by
  exact set_timestamps_preserves_unsettled_syn_offer br bm er em row row' on
    ((connSynOfferUnsettled_iff row).mpr (.inl ⟨hState, hSent⟩)) hSet

/-- An unsettled crossing also retains the Timestamp offer read by negotiation. -/
theorem set_timestamps_preserves_crossing_syn_offer {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (on : Bool)
    (hState : row.state = .SynReceived) (hCross : row.send_cold.crossing ≠ .Settled)
    (hSet : conn.Conn.set_timestamps br bm er em row on = ok row') :
    conn.Conn.syn_timestamp_offer br bm er em row' =
      conn.Conn.syn_timestamp_offer br bm er em row := by
  exact set_timestamps_preserves_unsettled_syn_offer br bm er em row row' on
    ((connSynOfferUnsettled_iff row).mpr (.inr ⟨hState, hCross⟩)) hSet

#print axioms connSynOfferUnsettled_iff
#print axioms set_timestamps_preserves_unsettled_syn_offer
#print axioms syn_offer_unsettled_readback
#print axioms set_timestamps_preserves_crossing_syn_offer
#print axioms syn_timestamp_offer_readback
#print axioms set_timestamps_readback
#print axioms set_timestamps_preserves_sent_syn_offer
#print axioms calls_sockets
#print axioms open_active_rfc
#print axioms calls_rfc
#print axioms send_after_close_rfc

/-! ## Keep-alive control -/

section KeepAlive

open TcpLayerScoreboard (bind_ok_inv)

variable {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem arm_idle_keep_alive_fields {row final : conn.Conn B E}
    (h : alive.Conn.arm_idle bR bM eR eM row = ok final) :
    final.keep_alive_ms = row.keep_alive_ms ∧ final.probes_unanswered = row.probes_unanswered ∧
      final.keep_alive_owed = row.keep_alive_owed := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← Result.ok_injective h]
  exact ⟨rfl, rfl, rfl⟩

/-- Disabling keep-alive discards its unanswered probes and cancels pending sends. -/
theorem set_keep_alive_off_readback {row final : conn.Conn B E}
    (h : alive.Conn.set_keep_alive bR bM eR eM row seq.FAR = ok final) :
    final.keep_alive_ms = seq.FAR ∧ final.probes_unanswered = 0#u8 ∧ final.keep_alive_owed = .No := by
  unfold alive.Conn.set_keep_alive at h
  obtain ⟨prepared, _, h⟩ := bind_ok_inv h
  obtain ⟨inc, _, h⟩ := bind_ok_inv h
  have resetCount : (if prepared.settings.keep_alive_ms = seq.FAR then
      ok { inc with probes_unanswered := 0#u8 }
      else if seq.FAR = seq.FAR then ok { inc with probes_unanswered := 0#u8 } else ok inc) =
      ok { inc with probes_unanswered := 0#u8 } := by
    simp
  have disabled : alive.clamp_idle_ms seq.FAR = ok seq.FAR := by
    unfold alive.clamp_idle_ms
    rw [ite_eq_left rfl]
  rw [resetCount, bind_ok, disabled, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨settled, settledRun, h⟩ := bind_ok_inv h
  obtain ⟨hms, hcount, howed⟩ := arm_idle_keep_alive_fields h
  rw [hms, hcount, howed]
  unfold alive.Conn.settle_idle at settledRun
  simp only [lift, bind_ok] at settledRun
  split at settledRun <;> (rw [← Result.ok_injective settledRun]; exact ⟨rfl, rfl, rfl⟩)

#print axioms set_keep_alive_off_readback

/-- A user timeout change keeps the keep-alive interval and can only clear its counter. -/
theorem set_user_timeout_keep_alive_readback {row final : conn.Conn B E} {delay : U64}
    (h : alive.Conn.set_user_timeout bR bM eR eM row delay = ok final) :
    final.keep_alive_ms = row.keep_alive_ms ∧
      final.probes_unanswered.val ≤ row.probes_unanswered.val := by
  unfold alive.Conn.set_user_timeout at h
  obtain ⟨prepared, keep, h⟩ := bind_ok_inv h
  have before : prepared.keep_alive_ms = row.keep_alive_ms ∧
      prepared.probes_unanswered.val ≤ row.probes_unanswered.val := by
    unfold alive.Conn.start_keeping alive.Conn.idle_on at keep
    cases idle : row.incarnation.idle with
    | Off =>
      simp only [idle, bind_ok, Bool.false_eq_true, ↓reduceIte] at keep
      split at keep <;> (rw [← Result.ok_injective keep]; exact ⟨rfl, Nat.zero_le _⟩)
    | On =>
      simp only [idle, bind_ok, ↓reduceIte] at keep
      rw [← Result.ok_injective keep]
      exact ⟨rfl, le_rfl⟩
  obtain ⟨inc, hinc, h⟩ := bind_ok_inv h
  have hprobes : inc.probes_unanswered = prepared.incarnation.probes_unanswered := by
    split at hinc
    · obtain ⟨⟨_, _⟩, _, hResult⟩ := bind_ok_inv hinc
      simp only [uncurry_apply_pair] at hResult
      rw [← Result.ok_injective hResult]
    · rw [← Result.ok_injective hinc]
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨settled, settledRun, h⟩ := bind_ok_inv h
  obtain ⟨hms, hcount, _⟩ := arm_idle_keep_alive_fields h
  rw [hms, hcount]
  unfold alive.Conn.settle_idle at settledRun
  simp only [lift, bind_ok] at settledRun
  split at settledRun <;>
    (rw [← Result.ok_injective settledRun]
     exact ⟨before.1, hprobes.le.trans before.2⟩)

#print axioms set_user_timeout_keep_alive_readback


end KeepAlive

end TcpLayerUser
