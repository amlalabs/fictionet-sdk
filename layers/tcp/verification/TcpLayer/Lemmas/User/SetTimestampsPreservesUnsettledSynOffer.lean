import TcpLayer.Effect.User.OpenPassiveRefusal
import TcpLayer.Effect.User.OpenActiveRefusal
import FictionetLayerTcp
import TcpProtoSpec.Endpoint
import Sockets.Spec.Core
import TcpProtoSpec.SackRecovery
import Pool
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Effect.User.CloseRefusal
import TcpLayer.Effect.User.InvalidRemote
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Effect.User.UnspecifiedRemote
import TcpLayer.Effect.Conn.SetTimestamps
import TcpLayer.Effect.Conn.SynOfferUnsettled
import TcpLayer.Effect.Conn.SynTimestampOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerUser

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

/-! ## The calls against `rfc/tcp` -/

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
  · cases hs : c.state <;> simp_all [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal]
  · simp_all [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal]
  · simp_all [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal]

theorem close_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.close_refusal c = ok (some e))
    (afterFin : c.state = conn.State.FinWait1 ∨ c.state = conn.State.FinWait2 ∨
      c.state = conn.State.Closing ∨ c.state = conn.State.LastAck ∨
      c.state = conn.State.TimeWait → c.send.fin ≠ conn.Fin.None) :
    (e = .ConnectionClosing ∧ c.send.fin ≠ conn.Fin.None) ∨
    (e = .ConnectionDoesNotExist ∧ c.state = conn.State.Closed) := by
  cases hf : c.send.fin
  · cases hs : c.state <;> simp_all [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal]
  · simp_all [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal]
  · simp_all [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal]

theorem abort_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.abort_refusal c = ok (some e)) :
    e = .ConnectionDoesNotExist ∧ c.state = conn.State.Closed := by
  cases hs : c.state <;> simp_all [TcpEffect.abort_refusal_eq, TcpEffect.abortRefusal]

theorem open_passive_refusals {B E : Type} (c : conn.Conn B E) (e : user.CallError)
    (h : user.Conn.open_passive_refusal c = ok (some e)) :
    (e = .RemoteSocketUnspecified ∧ c.state = conn.State.Listen) ∨
    (e = .ConnectionAlreadyExists ∧ c.state ≠ conn.State.Closed ∧ c.state ≠ conn.State.Listen) := by
  cases hs : c.state <;> simp_all [TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal]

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
    cases hf : c.send.fin <;> simp_all [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal]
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
    simp only [TcpEffect.invalid_remote_eq, TcpEffect.invalidRemote, TcpProtoSpec.Network.remoteGroup, hd, ok.injEq]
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
    simp only [TcpEffect.invalid_remote_eq, TcpEffect.invalidRemote, TcpProtoSpec.Network.remoteGroup, hd, ok.injEq]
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
  rw [TcpEffect.unspecified_remote_eq] at hu
  rw [TcpEffect.invalid_remote_eq] at hg
  cases g <;> cases hs : c.state <;> simp_all [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal]

theorem open_active_rejects {B E : Type} (c : conn.Conn B E) (ends : conn.Ends)
    (hu : user.unspecified_remote ends.network = ok false)
    (hg : user.invalid_remote ends.network = ok true) (port : ends.remote_port ≠ 0#u16)
    (hs : c.state = conn.State.Closed ∨ c.state = conn.State.Listen) :
    user.Conn.open_active_refusal c ends = ok (some user.CallError.InvalidRemote) := by
  rw [TcpEffect.unspecified_remote_eq] at hu
  rw [TcpEffect.invalid_remote_eq] at hg
  rcases hs with hs | hs <;> simp_all [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal]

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
    cases hn : ends.network <;> simp_all [TcpEffect.unspecified_remote_eq, TcpEffect.unspecifiedRemote]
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
  rewrite [conn.Conn.syn_timestamp_offer_eq]; unfold connSynTimestampOffer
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
  rewrite [conn.Conn.syn_offer_unsettled_eq]; unfold connSynOfferUnsettled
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
  rewrite [conn.Conn.set_timestamps_eq]
  rw [syn_offer_unsettled_readback]
  by_cases h : connSynOfferUnsettled row = true
  · simp only [bind_ok, ite_eq_left h, conn.Conn.send_cold, conn.Conn.offer_timestamps]
    cases row.incarnation.send_cold.active_ts_offer <;> simp [bind_ok, uncurry_apply_pair]
    split <;> rfl
  · simp only [bind_ok, ite_eq_right h]

/-- Turning the Timestamps offer off never turns the SYN's offer on. -/
theorem set_timestamps_offer_le {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (on : Bool)
    (run : conn.Conn.set_timestamps br bm er em row on = ok row') (off : on = false)
    (offered : connSynTimestampOffer row' = true) : connSynTimestampOffer row = true := by
  rw [set_timestamps_readback] at run
  obtain rfl := Result.ok_injective run
  subst off
  revert offered
  unfold connSynTimestampOffer
  simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps]
  cases active : row.incarnation.send_cold.active_ts_offer <;>
    cases unsettled : connSynOfferUnsettled row <;>
    by_cases offer : row.settings.offer_timestamps = true <;> simp [offer]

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
  simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, conn.Conn.syn_timestamp_offer_eq]
  cases row.incarnation.send_cold.active_ts_offer
  · by_cases h : row.settings.offer_timestamps = true <;> simp [h]
  · rfl
  · rfl

#print axioms connSynOfferUnsettled_iff
#print axioms set_timestamps_preserves_unsettled_syn_offer
#print axioms syn_offer_unsettled_readback
#print axioms syn_timestamp_offer_readback
#print axioms set_timestamps_readback
#print axioms open_active_rfc
#print axioms calls_rfc
#print axioms send_after_close_rfc

end TcpLayerUser
