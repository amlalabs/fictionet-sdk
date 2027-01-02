import IpLayer.Lemmas.Id4.IdsOwe
import IpLayer.Lemmas.MessageLost
import IpLayer.Lemmas.ReportDropRuns

/-! # What handing a datagram back leaves of the host

`GivenBack`: the room check drops the messages at the front that no longer fit their path, and then the host owes the error, keeps
silent, or loses the error to its memory (`MessageLost.given_back`). It is the same for both versions of IP. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What the host says at `t` of the datagram `p` handed back: what it owes for it, or that the memory refused the error. -/
inductive AnswersBack (t : Nat) (p : Bytes) (link : StackBoundary.LinkCast) (why : HandBack) : Whole.Ev → Prop
  | four (owe : List StackBoundary.Frame) : AnswersBack t p link why (.handBack4 t p link why owe)
  | six (owe : Option StackBoundary.Frame) : AnswersBack t p link why (.handBack6 t p link why owe)
  | lost (no : Machines.Storage.Refusal) : AnswersBack t p link why (.refused (.handedBack t p link why) no)

/-- The call gives the host `h'` and the state `q'` by the events `es`: the drops of the room check, and the answer. -/
structure GivenBack (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat) (p : Bytes)
    (link : StackBoundary.LinkCast) (why : HandBack) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es : List Whole.Ev) (q' : Whole.State) :
    Prop where
  events : ∃ (drops : List StackBoundary.Frame) (ev : Whole.Ev),
    es = drops.map (.outTooBig t) ++ [ev] ∧ AnswersBack t p link why ev
  ids : ∀ i : Whole.Ids4, i.Idle (hostIds s.host) → IdsRun mem (hostOf c e4 e6 g4 g6) c q i es q' (hostIds h')
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q'
  reasm : q'.reasm = q.reasm
  clock : h'.now = s.host.now

theorem MessageLost.given_back {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q left : Whole.State} {now : U64}
    {t len : Nat} {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {no : Machines.Storage.Refusal}
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {drops : List StackBoundary.Frame} {p : Bytes}
    (lost : MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now t false len h' no ring left drops) (short : len ≤ longestError p)
    (inv : IpInv mem c e4 e6 g4 g6 s q) (link : StackBoundary.LinkCast) (why : HandBack) :
    GivenBack mem c e4 e6 g4 g6 s q t p link why h'
      (drops.map (.outTooBig t) ++ [.refused (.handedBack t p link why) no]) { left with refused := left.refused ++ [no] } where
  events := ⟨drops, _, rfl, .lost no⟩
  ids i idle := by
    have asks := lost.asks short
    rw [lost.same]
    exact (IdsRun.queue_drops lost.prefix_.runs).snoc
      (.inr ⟨_, _, rfl, (lost.asked.lost rfl).grows, asks.1, asks.2, rfl⟩) (.silent rfl idle)
  inv := lost.ip_inv inv
  reasm := by change left.reasm = q.reasm; rw [lost.prefix_.state]
  clock := by rw [lost.same]

end IpLayerTop
