import UdpLayer.Effect.First
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Top.CanGo

/-! # Effect of UDP's `pull`

One `pull` answers one thing. A refusal IP gave a datagram comes first (`owed`): `pull` names its
socket and why, and takes the next datagram of a failed IPv6 lookup into the free place. Else it
looks at the datagram the socket whose turn it is sends next (`NextTurn`): one that can go is left
for `prepare` (`ready`), and `unsendable` judges any other (`judged`). The only proof that unfolds
`pull`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple

/-- What UDP answers a pull. -/
abbrev PulledUp := fictionet_core.layer.Pulled
  (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) fictionet_interface_datagrams.IcmpMessage)

/-- The socket whose turn it is to send at `now`, and the state after: no
datagram deferred at another time waits any more. -/
structure NextTurn (s : Udp X M P R AD) (now : U64) (turn : Option Usize) (s1 : Udp X M P R AD) : Prop where
  /-- Datagrams deferred at another time wait no more. -/
  retried : Udp.retry_at mem s now = ok s1
  /-- The next socket with a datagram that does not wait. -/
  next : Udp.next_sender mem s1 = ok turn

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

/-- `pull`'s answer is one of its runs. -/
theorem pulls_of_pull {s s' : Udp X M P R AD} {now : U64} {p : PulledUp}
    (run : (UdpTakes mem).pull s now = ok (p, s')) : Pulls mem s now p s' := by
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem s now = ok (p, s') at run
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull at run
  cases owes : s.send_error with
  | some why =>
    simp only [owes] at run
    obtain ⟨_, refill, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .owed owes refill
  | none =>
    simp only [owes] at run
    obtain ⟨s1, retried, run⟩ := Library.bind_ok_inv run
    obtain ⟨turn, found, run⟩ := Library.bind_ok_inv run
    have next : NextTurn mem s now turn s1 := ⟨retried, found⟩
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
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem s now = ok (p, s')
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
  have ask {s1 : Udp X M P R AD} {m : Meta} {can : Bool} (goes : CanGo mem s1 m can) :
      ∃ b, unspecified_source mem m s1.bootstrap = ok b ∧
        (if b then Udp.boots mem s1 m else Udp.sendable mem s1 m) = ok can := by
    cases goes with
    | acquiring source sendable => exact ⟨_, source, sendable⟩
    | sourced source sendable => exact ⟨_, source, sendable⟩
  cases run with
  | owed owes refill => simp only [owes, refill, Std.bind_ok]
  | idle free turn => simp only [free, turn.retried, turn.next, Std.bind_ok]
  | empty free turn first => simp only [free, turn.retried, turn.next, first, Std.bind_ok]
  | ready free turn first sendable =>
    obtain ⟨_, source, asked⟩ := ask sendable
    simp only [free, turn.retried, turn.next, first, source, asked, Std.bind_ok, ↓reduceIte]
  | judged free turn first unready verdict =>
    obtain ⟨_, source, asked⟩ := ask unready
    simp only [free, turn.retried, turn.next, first, source, asked, Std.bind_ok, Bool.false_eq_true,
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

/-- A pull leaves a sendable datagram of the only row untouched when no refusal
waits and nothing is deferred. -/
theorem pull_sendable_single (s : Udp X M P R AD) (now : U64) (m : Meta)
    (single : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok 1#usize)
    (first : Udp.first mem s 0#usize = ok (some m))
    (noRefusal : s.send_error = none) (noDeferral : s.deferred_at = core.num.U64.MAX)
    (sendable : Udp.queued_is_sendable mem s m = ok true) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).pull s now = ok (.Nothing, s) := by
  have turn : NextTurn mem s now (some 0#usize) s := by
    cases (first_effect mem s 0#usize _).mp first with
    | socket row next =>
      exact ⟨by simp [Udp.retry_at, noDeferral], UdpLayerRfc.next_sender_single mem single row (UdpQueue.at_some _ _ _ _ next)⟩
  unfold Udp.queued_is_sendable at sendable
  obtain ⟨acquiring, source, sendable⟩ := Library.bind_ok_inv sendable
  cases acquiring with
  | true => cases Library.ok_inj sendable
  | false => exact pull_of_pulls mem (.ready noRefusal turn first (.sourced source sendable))

/-- A pull returns the old IP refusal and refills the slot from the failed sockets. -/
theorem pull_ip_refusal_effect (s : Udp X M P R AD) (now : U64)
    {reason : fictionet_interface_datagrams.SendRefusal}
    (pending : s.send_error = some reason) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).pull s now =
      (do
        let next ← Udp.queue_failed_v6 mem { s with send_error := none }
        ok (.Up (.IpResult (some s.send_error_at) (.Refused reason)), next)) := by
  simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull,
    pending]

end UdpLayerSim
