import IpLayer.Lemmas.GivenBack
import IpLayer.Top.Form.HandBack
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelClose

/-! # A record handed back, in the log of a host without static routes

`IpRelPre.handed_back`: whatever stood in the log before, the call that hands the record `u` back ends in the relation again. Both
versions of IP use it, for a record just handed up and for one that waited in its reassembly. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What an answer to a datagram handed back takes and gives. -/
theorem AnswersBack.read {t : Nat} {p : Bytes} {link : StackBoundary.LinkCast} {why : HandBack} {ev : Whole.Ev}
    (back : AnswersBack t p link why ev) (H : Whole.Hosts) :
    let r := Whole.wholeAnyIds4 H ipChoices
    r.below ev = [] ∧ r.above ev = [.handBack p link why] ∧ r.up ev = [] ∧ r.down ev = [] ∧ r.time ev = some t := by
  cases back <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The drops of a room check show in no reading that is empty for each of them. -/
private theorem drops_quiet {β : Type} {read : Whole.Ev → List β} {t : Nat} (none_ : ∀ f, read (Whole.Ev.outTooBig t f) = [])
    (drops : List StackBoundary.Frame) (ev : Whole.Ev) : (drops.map (Whole.Ev.outTooBig t) ++ [ev]).flatMap read = read ev := by
  simp [List.flatMap_append, List.flatMap_map, none_]

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts} {c : Config} {e4 : List Cidr4}
  {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
  {why : fictionet_core.layer.PairRefusal
    (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))}

/-- A datagram handed back at `now`. -/
theorem IpRelPre.given_back (pre : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s l h q) {now : U64}
    (later : s.host.now.val ≤ now.val) {p : Bytes} {link : StackBoundary.LinkCast} {lacks : HandBack}
    {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {es : List Whole.Ev} {q' : Whole.State}
    (given : GivenBack mem c e4 e6 g4 g6 { s with host := { s.host with now } } q now.val p link lacks h' es q')
    (reads : ∀ ups, RfcFormIpReading.ipReading.above ups (.refusal why) = .handBack p link lacks) :
    IpRelPre mem H c e4 e6 g4 g6 ct zeroOk { s with host := h' } (l ++ es) (h ++ [.above (.refusal why)]) q' ∧
      (Whole.wholeAnyIds4 H ipChoices).At now.val es := by
  obtain ⟨drops, ev, rfl, back⟩ := given.events
  obtain ⟨below, above, up, down, time⟩ := back.read H
  have timed : ∀ e ∈ drops.map (Whole.Ev.outTooBig now.val) ++ [ev],
      (Whole.wholeAnyIds4 H ipChoices).time e = some now.val := by
    intro e member
    rcases List.mem_append.mp member with dropped | last
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; rfl
    · obtain rfl := List.mem_singleton.mp last; exact time
  have plain : ∀ e ∈ drops.map (Whole.Ev.outTooBig now.val) ++ [ev], ¬ e.Reconfig ∧ ¬ e.SetsHost := by
    intro e member
    rcases List.mem_append.mp member with dropped | last
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; exact ⟨id, id⟩
    · obtain rfl := List.mem_singleton.mp last; cases back <;> exact ⟨id, id⟩
  obtain ⟨runs, host⟩ := runs_append_steps pre.runs pre.host (given.ids _ (hostIds_idle rfl later))
    (fun e member => (plain e member).1) (fun e member => (plain e member).2)
  refine ⟨{
    runs, host, inv := given.inv, v6_entries := given.reasm.symm ▸ pre.v6_entries
    kept := kept_step runs.runs pre.kept ?_ ?_ ?_ ?_, now_eq := ?_ }, fun e member t at_ => ?_⟩
  · rw [drops_quiet (fun _ => rfl), below]; rfl
  · rw [drops_quiet (fun _ => rfl), above]; simp [Machines.Calls.tookAbove, reads]
  · rw [drops_quiet (fun _ => rfl), up]; exact .nil
  · rw [drops_quiet (fun _ => rfl), down]; exact .nil
  · rw [latest_append, latest_all_some _ _ _ timed (by simp), ← pre.now_eq, Nat.max_eq_right later]
    exact congrArg _ given.clock
  · exact (Option.some.inj ((timed e member).symm.trans at_)).symm

/-- An ICMP error handed back leaves the host as it was. -/
theorem IpRelPre.error_back (pre : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s l h q) (protocol : U8)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let ev : Whole.Ev := .errorBack protocol.val (RfcFormIpReading.ipErrorOf e)
    IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s (l ++ [ev]) (h ++ [.above (.refusal (.Neither (.Upward (.Error protocol e))))]) q ∧
      ∀ t, (Whole.wholeAnyIds4 H ipChoices).At t [ev] := by
  obtain ⟨runs, host⟩ := pre.snoc (q' := q) (e := .errorBack protocol.val (RfcFormIpReading.ipErrorOf e)) rfl id id (.still rfl)
  refine ⟨{
    runs, host, inv := pre.inv, v6_entries := pre.v6_entries
    kept := kept_step runs.runs pre.kept rfl rfl .nil .nil
    now_eq := by rw [latest_append, latest_singleton_none _ _ rfl, ← pre.now_eq, Nat.max_zero] }, fun t x member t' at_ => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  cases at_

/-- **The layer above hands back the record `u`** for `why`, at `now`: after the events `es₀` of the same call, or of none, the host
is related again. `call` is what the host does for a datagram; an error changes nothing. -/
theorem IpRelPre.handed_back {q₀ : Whole.State} {es₀ : List Whole.Ev} {now : U64}
    {u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {call : fictionet_interface_datagrams.Datagram (Slice U8) → Refused → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (start : IpLayerRuns.Runs H ipChoices l q₀)
    (sound : ∀ k r, (k, r) ∈ q₀.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (pre : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s (l ++ es₀) h q) (at_ : (Whole.wholeAnyIds4 H ipChoices).At now.val es₀)
    (backs : RfcFormIpReading.ipBackUp why u) (upward : ∃ up, u = .Upward up) (later : s.host.now.val ≤ now.val)
    (error : ∀ protocol e, u = .Upward (.Error protocol e) → s.host.now.val = now.val)
    (datagram : ∀ protocol d which, u = .Upward (.Transport protocol d) → ∃ h' es q', call d which = ok h' ∧
      GivenBack mem c e4 e6 g4 g6 { s with host := { s.host with now } } q now.val (wire d.packet.val) (castOf d.link)
        (handBackOf which) h' es q') :
    ∃ s' es, ((∃ protocol e, why = .Neither (.Upward (.Error protocol e)) ∧ s' = s) ∨
        ∃ protocol d which h', u = .Upward (.Transport protocol d) ∧ refusal_of why = ok (some (d, which)) ∧ call d which = ok h' ∧
          s' = { s with host := h' }) ∧
      IpRelEntries mem H c e4 e6 g4 g6 ct zeroOk s' (l ++ es) (h ++ [.above (.refusal why)]) ∧
      (Whole.wholeAnyIds4 H ipChoices).At now.val es ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es now.val now.val := by
  have both {es : List Whole.Ev} (late : (Whole.wholeAnyIds4 H ipChoices).At now.val es) :
      (Whole.wholeAnyIds4 H ipChoices).At now.val (es₀ ++ es) :=
    fun e member => (List.mem_append.mp member).elim (at_ e) (late e)
  have kind : (∃ protocol e, u = .Upward (.Error protocol e) ∧ why = .Neither (.Upward (.Error protocol e))) ∨
      ∃ protocol d which, u = .Upward (.Transport protocol d) ∧ refusal_of why = ok (some (d, which)) ∧
        ∀ ups, RfcFormIpReading.ipReading.above ups (.refusal why) =
          .handBack (wire d.packet.val) (castOf d.link) (handBackOf which) := by
    obtain ⟨up, rfl⟩ := upward
    obtain rfl | ⟨protocol, d, is, rfl⟩ := backs
    · cases up with
      | Transport protocol d =>
        exact .inr ⟨protocol, d, .Protocol, rfl, rfl, fun _ => by simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, handBackOf]⟩
      | Error protocol e => exact .inl ⟨protocol, e, rfl, rfl⟩
    · exact .inr ⟨protocol, d, .Port, is, rfl, fun _ => by simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, handBackOf]⟩
  obtain ⟨protocol, e, is, rfl⟩ | ⟨protocol, d, which, is, names, reads⟩ := kind
  · obtain ⟨done, late⟩ := pre.error_back protocol e
    rw [List.append_assoc] at done
    obtain ⟨es', qa, rel, at', onTime, -⟩ := done.close start sound (both (late _)) (.inr (error protocol e is))
    exact ⟨s, es', .inl ⟨protocol, e, rfl, rfl⟩, ⟨qa, rel⟩, at', onTime⟩
  · obtain ⟨h', es, q', called, back⟩ := datagram protocol d which is
    obtain ⟨done, late⟩ := pre.given_back later back reads
    rw [List.append_assoc] at done
    obtain ⟨es', qa, rel, at', onTime, -⟩ := done.close start sound (both late) (.inr (congrArg UScalar.val back.clock))
    exact ⟨_, es', .inr ⟨protocol, d, which, h', is, names, called, rfl⟩, ⟨qa, rel⟩, at', onTime⟩

end IpLayerTop
