import IpLayer.Lemmas.AskRoom
import IpLayer.Lemmas.ReportPrefixInv

/-! # A message that the memory refused

`MessageLost`: what is left of a host that had a place for a message, and asked its memory for the octets in vain. The host is one
between two calls again (`MessageLost.routed_inv`, `MessageLost.ip_inv`), and the rules allow the request (`MessageLost.asks`,
`MessageLost.late`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue IpLayerSend IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What is left of the host `host`, which owed `q`, when its memory refused by `no` the octets of a message of `len` octets. The
room check before it dropped `drops`, which left `ring` and `left`; a Time Exceeded (`timeout`) needs none. -/
structure MessageLost (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat) (timeout : Bool) (len : Nat)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : Machines.Storage.Refusal)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  prefix_ : ReportPrefix mem cfg host q now t ring left drops
  whole : timeout = true → left = q ∧ drops = []
  same : h' = { host with icmp := h'.icmp }
  asked : Asked mem ring left timeout len false h'.icmp [no]
  free : timeout = false → ring.len.val < ring.most.val

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q left : Whole.State} {now : U64} {t len : Nat} {timeout : Bool}
  {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {no : Machines.Storage.Refusal}
  {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {drops : List StackBoundary.Frame}

theorem MessageLost.routed_inv
    (lost : MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now t timeout len h' no ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } { left with refused := left.refused ++ [no] } := by
  rw [lost.same]
  exact (lost.prefix_.routed_inv inv).asked lost.asked

theorem MessageLost.ip_inv
    (lost : MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now t timeout len h' no ring left drops)
    (inv : IpInv mem c e4 e6 g4 g6 s q) :
    IpInv mem c e4 e6 g4 g6 { s with host := h' } { left with refused := left.refused ++ [no] } := by
  rw [lost.same]
  exact (lost.prefix_.ip_inv inv).asked lost.asked

/-- The ring asked for more octets once, and is as large as before. -/
theorem MessageLost.sameQueue (lost : MessageLost mem (hostOf c e4 e6 g4 g6) host q now t timeout len h' no ring left drops) :
    SameQueue mem [no] host.icmp h'.icmp :=
  lost.prefix_.sameQueue.trans lost.asked.same

/-- A reply is lost only while the rules have a place for it. -/
theorem MessageLost.place
    (lost : MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now t false len h' no ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) : left.messages < left.ring :=
  (lost.prefix_.routed_inv inv).room_iff.mpr (lost.free rfl)

/-- The room check comes first, and then the memory is asked. -/
theorem MessageLost.after_room {cfg : HostConfig} (lost : MessageLost mem cfg host q now t false len h' no ring left drops) :
    MessageLost mem cfg { host with icmp := ring } left now t false len h' no ring left [] :=
  { prefix_ := .unneeded, whole := nofun, same := lost.same, asked := lost.asked, free := lost.free }

theorem Asked.lost {room : Bool} {all : List Machines.Storage.Refusal} {ring' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (asked : Asked mem ring q timeout len room ring' all) (one : all = [no]) : NoRoom mem q timeout len no := by
  cases asked with
  | room => cases one
  | refused _ _ lost => cases one; exact lost

theorem _root_.FictionetSpec.Ip.Host.Whole.State.MayAsk.mono {a b : Nat} (may : q.MayAsk a no) (le : a ≤ b) : q.MayAsk b no := by
  unfold Whole.State.MayAsk at *
  omega

theorem _root_.FictionetSpec.Ip.Host.Whole.State.Asks.mono {a b : Nat} (asks : q.Asks a) (le : a ≤ b) : q.Asks b :=
  asks.imp_right fun more => more.trans_le (Nat.add_le_add_left le _)

/-- The request for a reply of at most `n` octets is one that the host may make. -/
theorem MessageLost.asks {cfg : HostConfig} (lost : MessageLost mem cfg host q now t false len h' no ring left drops) {n : Nat}
    (short : len ≤ n) : left.Asks n ∧ left.MayAsk (left.kept + n) no := by
  have refused := lost.asked.lost rfl
  exact ⟨refused.late.mono short, refused.may.mono (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩

/-- A Time Exceeded about a fragment of `n` octets is lost only behind as many messages as there are slots, by a request that the
host may make. -/
theorem MessageLost.late {cfg : HostConfig} (lost : MessageLost mem cfg host q now t true len h' no ring left drops) {n : Nat}
    (short : len ≤ n + 48) : q.slots ≤ q.messages ∧ q.MayAsk (n + 48) no := by
  obtain ⟨rfl, -⟩ := lost.whole rfl
  have refused := lost.asked.lost rfl
  exact ⟨refused.late, refused.may.mono (by simpa using short)⟩

end IpLayerTop
