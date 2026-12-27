import UdpLayer.Effect.First
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.Rfc.SendQueue

/-! # Effect of UDP's `pull`

One `pull` answers one thing. A refusal IP gave a datagram comes first (`owed`): `pull` names its
socket and why, and takes the next datagram of a failed IPv6 lookup into the free place. Else it
looks at the first datagram of the socket whose turn it is (`NextTurn`): one that can go is left
for `prepare` (`ready`), and `unsendable` judges any other (`judged`). The only proof that unfolds
`pull`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- What UDP answers a pull. -/
abbrev PulledUp := fictionet_core.layer.Pulled
  (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) fictionet_interface_datagrams.IcmpMessage)

/-- The socket whose turn it is to send at `now`, and the state after sockets that waited at
another time wait no more. -/
inductive NextTurn (s : Udp X M P R AD) (now : U64) : Option Usize → Udp X M P R AD → Prop
  /-- No socket waits. -/
  | all {turn : Option Usize} (none_waits : s.deferred_at = core.num.U64.MAX)
      (next : Udp.next_sender mem s = ok turn) : NextTurn s now turn s
  /-- A socket waits. -/
  | some_wait {turn : Option Usize} {s1 : Udp X M P R AD} (waits : s.deferred_at ≠ core.num.U64.MAX)
      (next : Udp.next_sender_maybe_deferred mem s now = ok (turn, s1)) : NextTurn s now turn s1

/-- Whether the datagram `m` can go now: from its own source, or from the unspecified address while
the host acquires one. -/
inductive CanGo (s : Udp X M P R AD) (m : Meta) (can : Bool) : Prop
  | acquiring (source : unspecified_source mem m s.bootstrap = ok true)
      (sendable : Udp.sendable_unspecified mem s m = ok can) : CanGo s m can
  | sourced (source : unspecified_source mem m s.bootstrap = ok false)
      (sendable : Udp.sendable mem s m = ok can) : CanGo s m can

/-- The runs of `pull`. -/
inductive Pulls (s : Udp X M P R AD) (now : U64) : PulledUp → Udp X M P R AD → Prop
  /-- IP refused a datagram of the socket `s.send_error_at`. -/
  | owed {why : fictionet_interface_datagrams.SendRefusal} {s' : Udp X M P R AD}
      (owes : s.send_error = some why)
      (refill : Udp.queue_failed_v6 mem { s with send_error := none } = ok s') :
      Pulls s now (.Up (.IpResult (some s.send_error_at) (.Refused why))) s'
  /-- No socket has its turn. -/
  | idle {s1 : Udp X M P R AD} (free : s.send_error = none) (turn : NextTurn mem s now none s1) :
      Pulls s now .Nothing s1
  /-- The socket has no datagram queued. -/
  | empty {at_ : Usize} {s1 : Udp X M P R AD} (free : s.send_error = none)
      (turn : NextTurn mem s now (some at_) s1) (first : Udp.first mem s1 at_ = ok none) :
      Pulls s now .Nothing s1
  /-- The socket's first datagram can go. -/
  | ready {at_ : Usize} {m : Meta} {s1 : Udp X M P R AD} (free : s.send_error = none)
      (turn : NextTurn mem s now (some at_) s1) (first : Udp.first mem s1 at_ = ok (some m))
      (can : CanGo mem s1 m true) :
      Pulls s now .Nothing s1
  /-- It cannot go as it stands: its source is looked up, or it is dropped. -/
  | judged {at_ : Usize} {m : Meta} {s1 s' : Udp X M P R AD} {p : PulledUp} (free : s.send_error = none)
      (turn : NextTurn mem s now (some at_) s1) (first : Udp.first mem s1 at_ = ok (some m))
      (cannot : CanGo mem s1 m false)
      (verdict : UnsendableRun mem s1 at_ p s') :
      Pulls s now p s'

/-- The selection as `pull` and `prepare` write it. -/
theorem NextTurn.select {s s1 : Udp X M P R AD} {now : U64} {turn : Option Usize} (next : NextTurn mem s now turn s1) :
    (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, self2) ← Udp.next_sender_maybe_deferred mem s now
        ok (self2, at1)) = ok (s1, turn) := by
  cases next with
  | all none_waits found => rw [ite_eq_left none_waits, found, Std.bind_ok]
  | some_wait waits found => rw [ite_eq_right waits, found, Std.bind_ok, uncurry_apply_pair]

theorem nextTurn_of_select {s s1 : Udp X M P R AD} {now : U64} {turn : Option Usize}
    (select : (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, self2) ← Udp.next_sender_maybe_deferred mem s now
        ok (self2, at1)) = ok (s1, turn)) : NextTurn mem s now turn s1 := by
  split at select
  · rename_i none_waits
    obtain ⟨_, found, select⟩ := Library.bind_ok_inv select
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj select
    exact .all none_waits found
  · rename_i waits
    obtain ⟨⟨_, _⟩, found, select⟩ := Library.bind_ok_inv select
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj select
    exact .some_wait waits found

/-- `pull`'s answer is one of its runs. -/
theorem pulls_of_pull {s s' : Udp X M P R AD} {now : U64} {p : PulledUp}
    (run : (UdpTakes mem).pull s now = ok (p, s')) : Pulls mem s now p s' := by
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (p, s') at run
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  cases owes : s.send_error with
  | some why =>
    simp only [owes] at run
    obtain ⟨_, refill, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .owed owes refill
  | none =>
    simp only [owes] at run
    obtain ⟨⟨s1, turn⟩, select, run⟩ := Library.bind_ok_inv run
    have next := nextTurn_of_select mem select
    cases turn with
    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .idle owes next
    | some at_ =>
      obtain ⟨head, first, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .empty owes next first
      | some m =>
        obtain ⟨b, source, run⟩ := Library.bind_ok_inv run
        obtain ⟨can, asked, run⟩ := Library.bind_ok_inv run
        have sendable : CanGo mem s1 m can := by
          cases b with
          | true => exact .acquiring source asked
          | false => exact .sourced source asked
        cases can with
        | true => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .ready owes next first sendable
        | false => exact .judged owes next first sendable (unsendable_to_run mem run)

/-- A run gives `pull`'s answer. -/
theorem pull_of_pulls {s s' : Udp X M P R AD} {now : U64} {p : PulledUp}
    (run : Pulls mem s now p s') : (UdpTakes mem).pull s now = ok (p, s') := by
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (p, s')
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  have ask {s1 : Udp X M P R AD} {m : Meta} {can : Bool} (goes : CanGo mem s1 m can) :
      ∃ b, unspecified_source mem m s1.bootstrap = ok b ∧
        (if b then Udp.sendable_unspecified mem s1 m else Udp.sendable mem s1 m) = ok can := by
    cases goes with
    | acquiring source sendable => exact ⟨_, source, sendable⟩
    | sourced source sendable => exact ⟨_, source, sendable⟩
  cases run with
  | owed owes refill => simp only [owes, refill, Std.bind_ok]
  | idle free turn => simp only [free, turn.select mem, Std.bind_ok, uncurry_apply_pair]
  | empty free turn first => simp only [free, turn.select mem, first, Std.bind_ok, uncurry_apply_pair]
  | ready free turn first sendable =>
    obtain ⟨_, source, asked⟩ := ask sendable
    simp only [free, turn.select mem, first, source, asked, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
  | judged free turn first unready verdict =>
    obtain ⟨_, source, asked⟩ := ask unready
    simp only [free, turn.select mem, first, source, asked, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte, unsendable_of_run mem verdict]

/-- The runs of `pull` are its answers. -/
theorem pull_effect (s s' : Udp X M P R AD) (now : U64) (p : PulledUp) :
    (UdpTakes mem).pull s now = ok (p, s') ↔ Pulls mem s now p s' :=
  ⟨pulls_of_pull mem, pull_of_pulls mem⟩

/-- A pull that answers nothing owed nothing. -/
theorem pull_nothing_free {s s' : Udp X M P R AD} {now : U64}
    (run : (UdpTakes mem).pull s now = ok (.Nothing, s')) : s.send_error = none := by
  cases pulls_of_pull mem run with
  | idle free => exact free
  | empty free => exact free
  | ready free => exact free
  | judged free => exact free

/-- A single-row pull leaves a sendable head untouched if no refusal or
deferral needs processing. The facade can omit the mutable view in this case. -/
theorem pull_sendable_single (s : Udp X M P R AD) (now : U64) (socket : Socket M P)
    (m : Meta)
    (single : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok 1#usize)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows 0#usize = ok (some socket))
    (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
    (noRefusal : s.send_error = none) (noDeferral : s.deferred_at = core.num.U64.MAX)
    (sendable : Udp.queued_is_sendable mem s m = ok true) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (.Nothing, s) := by
  have nonempty : socket.tx.len ≠ 0#usize := by
    intro zero
    simp [Queue.front, zero] at front
  have selected := UdpLayerRfc.next_sender_single mem single row nonempty
  have head : Udp.first mem s 0#usize = ok (some m) :=
    (first_effect mem s 0#usize (some m)).2 (.socket row front)
  unfold Udp.queued_is_sendable at sendable
  obtain ⟨acquiring, source, sendable⟩ := Library.bind_ok_inv sendable
  cases acquiring with
  | true => cases Library.ok_inj sendable
  | false => exact pull_of_pulls mem (.ready noRefusal (.all noDeferral selected) head (.sourced source sendable))

/-- A pull returns the old IP refusal and refills the slot from the failed sockets. -/
theorem pull_ip_refusal_effect (s : Udp X M P R AD) (now : U64)
    {reason : fictionet_interface_datagrams.SendRefusal}
    (pending : s.send_error = some reason) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now =
      (do
        let next ← Udp.queue_failed_v6 mem { s with send_error := none }
        ok (.Up (.IpResult (some s.send_error_at) (.Refused reason)), next)) := by
  simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
    pending]

end UdpLayerSim
