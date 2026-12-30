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
those estimates, over the same link. -/
theorem FirstFits.counting {hc : HostConfig} {now : Nat} {expiry : U64} {q at_now : Whole.State}
    {rest : List StackBoundary.Frame} (fits : FirstFits hc { at_now with owed := rest })
    (paths : at_now.paths = (countingAt now expiry q).paths) (cfg : at_now.cfg6 hc = q.cfg6 hc) :
    FirstFits hc { countingAt now expiry q with owed := rest } := fun f behind head six => by
  have fits := fits f behind head six
  change _ ≤ min (at_now.cfg6 hc).mtu6 (at_now.paths.sendLimit (at_now.cfg6 hc) _) at fits
  rw [cfg, paths] at fits
  exact fits

/-- What `drops` and `rest` are when the messages owed in `q` make room at `now`: `drops` go from
the head, each with the rest of its datagram, and `rest` stay. Something goes only when the ring is full, and only what is longer
than its path allows by the estimates of `q`, so that the rules let it go (`RoomMade.run`). When something went, or the
reply found no place (`unanswered`), exactly the messages before the first one that fits its path
at `now` went, so the head of `rest` fits, if there is one. -/
structure RoomMade (hc : HostConfig) (now : Nat) (expiry : U64) (q : Whole.State)
    (drops rest : List StackBoundary.Frame) (unanswered : Prop) : Prop where
  went : WholeDrops (outgrown (q.cfg6 hc) q.paths ·) q.owed drops rest
  full : drops ≠ [] → q.ring ≤ q.messages
  stops : drops ≠ [] ∨ unanswered → FirstFits hc { countingAt now expiry q with owed := rest }

variable {hc : HostConfig} {now : Nat} {expiry : U64} {q : Whole.State}
  {drops rest : List StackBoundary.Frame} {unanswered wanting : Prop}

/-- No message goes, and no reply was wanting. -/
theorem RoomMade.nil (answered : ¬ unanswered := by exact fun no => no) :
    RoomMade hc now expiry q [] q.owed unanswered where
  went := .nil
  full := fun some_ => absurd rfl some_
  stops := fun due => due.elim (absurd rfl) (absurd · answered)

/-- The same drops in a state `other` that owes the same messages in the same ring over the same
paths; `wanting` is no more than what was wanting. -/
theorem RoomMade.frame {other : Whole.State}
    (room : RoomMade hc now expiry q drops rest unanswered) (same : wanting → unanswered)
    (owed : other.owed = q.owed := by rfl) (ring : other.ring = q.ring := by rfl)
    (paths : other.paths = q.paths := by rfl) (cfg : other.cfg6 hc = q.cfg6 hc := by rfl) :
    RoomMade hc now expiry other drops rest wanting where
  went := by rw [cfg, paths, owed]; exact room.went
  full := fun some_ => by rw [ring, Whole.State.messages, owed]; exact room.full some_
  stops := fun due => (room.stops (due.imp_right same)).counting (at_now := countingAt now expiry q)
    (by unfold countingAt; rw [paths]) cfg.symm

/-- The rules let the drops go one after the other (`Whole.Ev.outTooBig`), and nothing else changes. -/
theorem RoomMade.run (room : RoomMade hc now expiry q drops rest unanswered) (t : Nat) :
    Machines.Rfc.Runs (· = q) (Whole.Step hc ipChoices) (drops.map (Whole.Ev.outTooBig t)) { q with owed := rest } :=
  room.went.run (fun owed => { q with owed }) (Whole.Ev.outTooBig t) fun _ long _ =>
    outTooBig_step (q := { q with owed := _ }) rfl long t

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
