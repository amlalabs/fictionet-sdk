import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6

/-! # Room for a reply in a full ring of owed messages

A full ring makes room for a reply: the messages at its head that no longer fit their path go, one
after the other, and the first that fits stays (`RoomMade`). A path estimate counts only while it
holds at the time of the call (`countingAt`). A reassembly may end with no reply because the ring
is still full (`RingRefuses`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerFrontFitting

/-- `q` with the IPv6 path estimates that count at `now`: each holds until `expiry` after its last
Packet Too Big. -/
def countingAt (now : Nat) (expiry : U64) (q : Whole.State) : Whole.State :=
  { q with paths := { q.paths with paths := q.paths.paths.filter (IpLayerPmtu.keep6At now expiry) } }

/-- What fits is read over the estimates that count at `now` from any state `at_now` that has just
those estimates, over the same link, and owes the same messages. -/
theorem FitRest.counting {hc : HostConfig} {now : Nat} {expiry : U64} {q at_now left : Whole.State}
    {rest : List StackBoundary.Frame} (fit : FitRest hc at_now left)
    (shape : left = { at_now with owed := left.owed }) (stays : left.owed = rest)
    (owed : at_now.owed = q.owed) (paths : at_now.paths = (countingAt now expiry q).paths)
    (cfg : at_now.cfg6 hc = q.cfg6 hc) :
    FitRest hc (countingAt now expiry q) { countingAt now expiry q with owed := rest } := by
  subst stays
  have link : (countingAt now expiry q).cfg6 hc = at_now.cfg6 hc := cfg.symm
  refine { rest := ?_, fits := fun f behind head six => ?_ }
  · rw [link, ← paths]
    exact fit.rest.trans (congrArg _ owed)
  · have fits := fit.fits f behind head six
    rw [shape] at fits
    show _ ≤ min ((countingAt now expiry q).cfg6 hc).mtu6
      ((countingAt now expiry q).paths.sendLimit ((countingAt now expiry q).cfg6 hc) (Whole.key6 f.bytes))
    rw [link, ← paths]
    exact fits

/-- What stays starts at the first message that fits: the messages `drops` ahead of it do not, and the
head of `rest` does. -/
theorem FitRest.of_drops {hc : HostConfig} {q : Whole.State} {drops rest : List StackBoundary.Frame}
    (owed : q.owed = drops ++ rest) (gone : ∀ f ∈ drops, outgrown (q.cfg6 hc) q.paths f = true)
    (head : ∀ f behind, rest = f :: behind → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min (q.cfg6 hc).mtu6 (q.paths.sendLimit (q.cfg6 hc) (Whole.key6 f.bytes))) :
    FitRest hc q { q with owed := rest } where
  rest := by
    show rest = q.owed.dropWhile _
    rw [owed, List.dropWhile_append_of_pos gone]
    cases rest with
    | nil => rfl
    | cons f behind =>
      refine (List.dropWhile_cons_of_neg fun big => ?_).symm
      unfold outgrown at big
      rw [Bool.and_eq_true, decide_eq_true_eq (p := _ < _)] at big
      exact Nat.not_lt.mpr (head f behind rfl big.1) big.2
  fits := head

/-- What `drops` and `rest` are when the messages owed in `q` make room at `now`: `drops` go from
the head and `rest` stay. Something goes only when the ring is full, and only what is longer than its
path allows by the estimates of `q`, so that the rules let it go (`RoomMade.run`). When something went, or the
reply found no place (`unanswered`), exactly the messages before the first one that fits its path
at `now` went, so the head of `rest` fits, if there is one. -/
structure RoomMade (hc : HostConfig) (now : Nat) (expiry : U64) (q : Whole.State)
    (drops rest : List StackBoundary.Frame) (unanswered : Prop) : Prop where
  owed : q.owed = drops ++ rest
  full : drops ≠ [] → q.ring ≤ q.messages
  long : ∀ f ∈ drops, outgrown (q.cfg6 hc) q.paths f = true
  stops : drops ≠ [] ∨ unanswered →
    FitRest hc (countingAt now expiry q) { countingAt now expiry q with owed := rest }

variable {hc : HostConfig} {now : Nat} {expiry : U64} {q : Whole.State}
  {drops rest : List StackBoundary.Frame} {unanswered wanting : Prop}

/-- No message goes, and no reply was wanting. -/
theorem RoomMade.nil (answered : ¬ unanswered := by exact fun no => no) :
    RoomMade hc now expiry q [] q.owed unanswered where
  owed := rfl
  full := fun some_ => absurd rfl some_
  long := fun _ inside => by cases inside
  stops := fun due => due.elim (absurd rfl) (absurd · answered)

/-- The same drops in a state `other` that owes the same messages in the same ring over the same
paths; `wanting` is no more than what was wanting. -/
theorem RoomMade.frame {other : Whole.State}
    (room : RoomMade hc now expiry q drops rest unanswered) (same : wanting → unanswered)
    (owed : other.owed = q.owed := by rfl) (ring : other.ring = q.ring := by rfl)
    (paths : other.paths = q.paths := by rfl) (cfg : other.cfg6 hc = q.cfg6 hc := by rfl) :
    RoomMade hc now expiry other drops rest wanting where
  owed := owed.trans room.owed
  full := fun some_ => by rw [ring, Whole.State.messages, owed]; exact room.full some_
  long := by rw [cfg, paths]; exact room.long
  stops := fun due => (room.stops (due.imp_right same)).counting rfl rfl owed.symm
    (by unfold countingAt; rw [paths]) cfg.symm

/-- The rules let the first message owed go when it is longer than its path allows. -/
theorem outTooBig_step {ch : Choices} {f : StackBoundary.Frame} (owed : q.owed = f :: rest)
    (long : outgrown (q.cfg6 hc) q.paths f = true) (t : Nat) :
    Whole.Step hc ch q (.outTooBig t f) { q with owed := rest } := by
  unfold outgrown at long
  rw [Bool.and_eq_true, decide_eq_true_eq (p := _ < _)] at long
  exact StepOutTooBigFacts.step (rest := rest)
      { owed_head := owed, is_ipv6 := long.1, too_big := long.2, state_eq := rfl }

/-- The rules let the drops go one after the other (`Whole.Ev.outTooBig`), and nothing else changes. -/
theorem RoomMade.run (room : RoomMade hc now expiry q drops rest unanswered) (t : Nat) :
    Machines.Rfc.Runs (· = q) (Whole.Step hc ipChoices) (drops.map (Whole.Ev.outTooBig t)) { q with owed := rest } := by
  have run := drops_run (S := Whole.Step hc ipChoices) (fun owed => { q with owed }) (Whole.Ev.outTooBig t) rest drops
    fun f member more => outTooBig_step (q := { q with owed := f :: more }) rfl (room.long f member) t
  rwa [← room.owed] at run

/-- The rule by which the reassembly `k` ends with an ICMPv6 error to report: the packet it completes
has an error. No room is made for that report, though a packet that comes whole with the same error gets it: **ours**,
`rfc/ip/DEVIATIONS.md`. -/
def EndsInError6 (hc : HostConfig) (q : Whole.State) (k : Key) : Prop :=
  ∃ r n z body code e, (k, r) ∈ q.reasm ∧ Finished r n z ∧ Reassembles r.fragments n body ∧
    ReassemblyEcn r.fragments code ∧
    FictionetSpec.Ip.Ipv6HasError (protocolConfig6 hc) (rebuildEcn6 z body code) e

/-- The event `ev` ends in `q` a reassembly whose datagram asks for a reply, and only because the
ring is full: with nothing owed the rules do not let `ev` happen. An IPv6 reassembly that ends in an error is left out
(`¬ EndsInError6`): for it no room is made. -/
def RingRefuses (hc : HostConfig) (q : Whole.State) : Whole.Ev → Prop
  | .dropReasm4 k => ¬ ∃ q', Whole.Step hc ipChoices { q with owed := [] } (.dropReasm4 k) q'
  | .dropReasm6 k =>
    (¬ ∃ q', Whole.Step hc ipChoices { q with owed := [] } (.dropReasm6 k) q') ∧ ¬ EndsInError6 hc q k
  | _ => False

/-- An IPv4 reassembly dropped for a reason other than the ring. -/
theorem not_ringRefuses_drop4 {hc : HostConfig} {q : Whole.State} {k : Key} {r : Reassembly}
    (mem : (k, r) ∈ q.reasm) (key : ∃ s d p i, k = .v4 s d p i)
    (reason : ∀ q, Nonempty (Reasm4DropReason hc q r)) : ¬ RingRefuses hc q (.dropReasm4 k) :=
  fun refused => refused ⟨_, StepDropReasm4Facts.step_of (r := r) mem key (reason _) rfl⟩

/-- An IPv6 reassembly dropped for a reason other than the ring. -/
theorem not_ringRefuses_drop6 {hc : HostConfig} {q : Whole.State} {k : Key} {r : Reassembly}
    (mem : (k, r) ∈ q.reasm) (key : ∃ s d i, k = .v6 s d i)
    (reason : ∀ q, Nonempty (Reasm6DropReason hc ipChoices q r)) : ¬ RingRefuses hc q (.dropReasm6 k) :=
  fun refused => refused.1 ⟨_, StepDropReasm6Facts.step_of (r := r) mem key (reason _) rfl⟩

end IpLayerFrontFitting
