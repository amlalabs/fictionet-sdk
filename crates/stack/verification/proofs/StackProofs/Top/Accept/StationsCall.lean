import UdpLayer.Top.MatchedLists
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Accept.StationsFront
import StackProofs.Top.Accept.StationsOwnFrame
import StackProofs.Top.Accept.StationsRedirect
import StackProofs.Top.Accept.StationsRows
import StackProofs.Top.Accept.StationsSettings
import StackProofs.Top.Accept.StationsTransportFrame
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # The stations of the frames of a call

A frame that a call writes is of a lower step or of a step of a transport, and each such step sends its frame to the
right station (`LowerProduced.station`, `TransportFrame.station`): `CallRan.station`. A later fragment goes along with the last
message of IP's own, which a frame before it carried (`CallRan.left`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- At each step of a poll that can write, the stack has the settings of the program. -/
theorem CallRan.settings (c : CallRan o s n call m next seen entries calls items g r step) (polls : call.isPoll = true)
    {turn : p.TransportTurn} (starts : TurnStarts after.ifaceState turn) {dev : p.D} {at_ : PublicModel p}
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_) :
    HasSettings turn.iface.stack (heldBy step.addressing false) g.routes := by
  have given := (PublicCall.given_after call).2
  have same : after.ifaceState.cx.given_routes.list = g.routes := by
    rw [given, ← c.stood.with_.settings.given.routes]
    cases call <;> first | rfl | cases polls
  have context : turn.iface.cx = after.ifaceState.cx := congrArg (·.1) starts.apart
  have clear : turn.iface.changed = false := (congrArg (·.2.1) starts.apart).trans starts.settled
  have has := reached.lower.hasSettings clear
  rwa [context, same, ← c.ran.shown.addressing_eq] at has

/-- The pairs that Link was told by the time of a step that can write are those of the text. -/
theorem CallRan.heard (c : CallRan o s n call m next seen entries calls items g r step) {rows : List (PublicStepRow p)}
    (listed : call.IpSteps (rows.map (·.step))) {row : PublicStepRow p} (inside : row ∈ rows) {part : List (PublicObservation p)}
    (first : part <+: seen) (follows : m.Follows part row.before) {turn : p.TransportTurn}
        (states : row.step.kind.states = some turn)
    {pair : Nat × List U8} (there : LinkLayerForm.Named row.before.linkLog row.before.linkEvents pair) : pair ∈ toldBy g step := by
  refine (c.stood.stations.named.inside c.ordered c.low c.ran c.stood.with_.settings.limit first follows there).resolve_left ?_
  rintro ⟨_, _, taught, -⟩
  cases call <;> cases c.ran.shown.said.symm.trans taught
  have is := List.mem_map_of_mem (f := (·.step)) inside
  rw [show rows.map (·.step) = _ from listed, List.mem_singleton] at is
  rw [is] at states; cases states

/-- What a step of the call wrote, behind the frames `sent`, leaves the last message of IP's own among the frames. -/
private theorem CallRan.left_row (c : CallRan o s n call m next seen entries calls items g r step)
    (ethernet : m.base.medium = .Ethernet)
    {rows : List (PublicStepRow p)} (listed : call.IpSteps (rows.map (·.step))) (steps : PublicStepRows p rows m seen next)
    {row : PublicStepRow p} (inside : row ∈ rows) {sent : List (List U8)}
    (left : LastLeft (toldBy g step) sent (lastOwn row.before.ipLog)) {by_ : IpCallAt p.ip}
    (one : ipCallsWriting row.step.calls = [by_]) {frame : List U8} (wrote : WroteFrame p (row.step.kind, by_) frame) :
    LastLeft (toldBy g step) (sent ++ [frame]) (lastIcmp4 (ipOwedOutputs row.before.ipLog ++ ipCallsSent row.step.calls)) := by
  obtain ⟨stands, part, _, within, follows, -⟩ := rows_stand steps row inside
  have first := (List.prefix_append ..).trans within
  have medium : row.before.base.medium = .Ethernet := by rw [follows.base]; exact ethernet
  obtain ⟨_, write, by_wrote, rfl⟩ := wrote
  rw [← ipCallsSent_writing, one]
  rcases by_wrote.lower_or_turn with ⟨turn, _, kind, made⟩ | ⟨turn, kind⟩
  · have states : row.step.kind.states = some turn := by rw [kind]; rfl
    have starts := listed.turn_starts (List.mem_map_of_mem inside) states
    obtain ⟨_, at_⟩ := stands.starts turn states
    have alone : ipCallsWriting [by_] = [by_] := ipCallsFraming_alone by_wrote.1
    obtain ⟨other, none_⟩ | ⟨_, f, sends, front, four, carries⟩ := LowerProduced.sent made (by rw [alone]; simp) at_.lower.called
      (at_.lower.medium.trans medium) (at_.lower.hasSettings ((congrArg (·.2.1) starts.apart).trans starts.settled)).broadcasts
      (fun _ member live => c.heard listed inside first follows states (at_.row_named medium member live)) at_.front
    · rw [alone] at none_
      rw [none_, List.append_nil]
      exact left.other fun ipv4 => absurd ipv4 other
    · rw [alone] at sends
      rw [sends, lastIcmp4_concat]
      split
      case isFalse other =>
        refine left.other fun ipv4 is => other ?_
        have hop := four ipv4
        simp [ownIcmp4, hop, (carries hop (front hop).long).1.protocol.symm.trans is]
      rename_i icmp
      have four : f.nextHop.length = 4 := by simp only [ownIcmp4, Bool.and_eq_true, beq_iff_eq] at icmp; exact icmp.1
      refine .own ?_
      obtain ⟨has, hop, same, station⟩ := carries four (front four).long
      obtain ⟨-, -, _, octets⟩ := id has
      exact has.carried same station fun all => ((front four).legal hop same ((bcastHop4_iff _ _).mpr all)).trans
        (long_carried (i := 16) octets (by have := has.long; omega)).symm
  · obtain ⟨_, _, _, _, unit, ⟨-, number⟩, frame⟩ := stands.frame kind by_wrote
    obtain ⟨_, at_⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
    have none_ : ipCallsSent [by_] = [] := by
      obtain ⟨op, _, _, _⟩ := by_
      cases op <;> first | rfl | cases unit
    rw [none_, List.append_nil]
    exact left.other (frame.notOfIp (at_.lower.medium.trans medium) number)

private theorem writing_of_framing {row : PublicStepRow p} (most : (ipCallsWriting row.step.calls).length ≤ 1)
    {wrote : List (List U8)} (made : List.Forall₂ (WroteFrame p) (stepsWriting [row.step]) wrote) :
    wrote = [] ∧ ipCallsSent row.step.calls = [] ∨
      ∃ by_ frame, wrote = [frame] ∧ ipCallsWriting row.step.calls = [by_] ∧ WroteFrame p (row.step.kind, by_) frame := by
  rw [stepsWriting, List.flatMap_singleton, ipCallsFraming] at made
  rw [← ipCallsSent_writing]
  match is : ipCallsWriting row.step.calls with
  | [] => rw [is] at made; cases made; exact .inl ⟨rfl, rfl⟩
  | [by_] =>
    rw [is, List.filter_cons, List.filter_nil] at made
    split at made
    · cases made with | cons one none_ => cases none_; exact .inr ⟨by_, _, rfl, rfl, one⟩
    · rename_i framed
      cases made
      refine .inl ⟨rfl, ?_⟩
      obtain ⟨op, _, _, _⟩ := by_
      cases op <;> first | rfl | exact absurd rfl framed
  | _ :: _ :: _ => rw [is] at most; simp at most

/-- **After the first steps `a` of a call**, one of the frames written carried the last message of IP's own (`LastLeft`). -/
theorem CallRan.left_after (c : CallRan o s n call m next seen entries calls items g r step) (ethernet : m.base.medium = .Ethernet)
    {rows : List (PublicStepRow p)} (listed : call.IpSteps (rows.map (·.step))) (steps : PublicStepRows p rows m seen next)
    {a b : List (PublicStepRow p)} (split_ : rows = a ++ b) {wrote : List (List U8)}
    (made : List.Forall₂ (WroteFrame p) (stepsWriting (a.map (·.step))) wrote) :
    LastLeft (toldBy g step) (g.sent.map Prod.snd ++ wrote)
      (lastIcmp4 (ipOwedOutputs m.ipLog ++ ipCallsSent (ipCallsOf (a.map (·.step))))) := by
  induction a using List.reverseRecOn generalizing b wrote with
  | nil =>
    cases made
    rw [List.append_nil, show ipCallsSent (ipCallsOf (List.map (·.step) ([] : List (PublicStepRow p)))) = [] from rfl,
        List.append_nil]
    refine (c.stood.stations.left ethernet).mono (List.append_subset.mpr
      ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ (List.filterMap_subset _ (List.subset_append_left _ _))⟩)
  | append_singleton a row ih =>
    have split_ : rows = a ++ row :: b := by rw [split_, List.append_assoc]; rfl
    rw [List.map_append, List.map_singleton, stepsWriting, List.flatMap_append] at made
    obtain ⟨old, new, went, one, rfl⟩ := UdpLayerTop.forall₂_split made
    have left := ih split_ went
    obtain ⟨_, _, _, _, walk⟩ := PublicCall.walked call listed
    have most := walk.1.single row.step (List.mem_map_of_mem (split_ ▸ by simp))
    have sent := (split_ ▸ steps : PublicStepRows p (a ++ row :: b) m seen next).sent_before
    rw [← sent] at left
    rw [show (a ++ [row]).map (·.step) = a.map (·.step) ++ [row.step] from List.map_append .., ipCallsOf_append, ipCallsSent_append,
      ← List.append_assoc (ipOwedOutputs _),
      ← sent, show ipCallsOf [row.step] = row.step.calls from List.flatMap_singleton ..]
    obtain ⟨rfl, none_⟩ | ⟨_, _, rfl, one, wrote⟩ := writing_of_framing most one
    · rwa [none_, List.append_nil, List.append_nil]
    · rw [← List.append_assoc]
      exact c.left_row ethernet listed steps (split_ ▸ by simp) left one wrote

/-- **After the call** one of the frames sent carried the last message of IP's own. -/
theorem CallRan.left (c : CallRan o s n call m next seen entries calls items g r step) (ethernet : m.base.medium = .Ethernet) :
    LastLeft (toldBy g step) (g.sent.map Prod.snd ++ step.wrote) (lastOwn next.ipLog) := by
  obtain ⟨_, listed, steps⟩ := c.ordered.valid.ipSteps
  rw [lastOwn, steps.models.sent]
  exact c.left_after ethernet listed steps.models (List.append_nil _).symm (steps_wrote listed c.ran)

private theorem flat_split {α β γ : Type} {f : α → List β} {R : β → γ → Prop} {l : List α} (most : ∀ a ∈ l, (f a).length ≤ 1)
    {before after : List γ} {c : γ} (all : List.Forall₂ R (l.flatMap f) (before ++ c :: after)) :
    ∃ a x b y, l = a ++ x :: b ∧ f x = [y] ∧ R y c ∧ List.Forall₂ R (a.flatMap f) before := by
  induction l generalizing before with
  | nil => cases before <;> cases all
  | cons x rest ih =>
    rw [List.flatMap_cons] at all
    match is : f x with
    | [] =>
      rw [is, List.nil_append] at all
      obtain ⟨a, x', b, y, rfl, one, rel, first⟩ := ih (fun a inside => most a (.tail _ inside)) all
      exact ⟨x :: a, x', b, y, rfl, one, rel, by rwa [List.flatMap_cons, is, List.nil_append]⟩
    | [y] =>
      rw [is, List.singleton_append] at all
      cases before with
      | nil => cases all with | cons rel _ => exact ⟨[], x, rest, y, rfl, is, rel, .nil⟩
      | cons w before =>
        cases all with
        | cons one all =>
          obtain ⟨a, x', b, y', rfl, here, rel, first⟩ := ih (fun a inside => most a (.tail _ inside)) all
          exact ⟨x :: a, x', b, y', rfl, here, rel, by rw [List.flatMap_cons, is, List.singleton_append]; exact .cons one first⟩
    | _ :: _ :: _ => have := most x (.head _); rw [is] at this; simp at this

/-- **On Ethernet, with no Redirect, an IPv4 frame that a poll writes from an address of the interface goes to the right
station.** `owes`: at each step that can write, the message that IP writes next has the hop the routes gave. -/
theorem CallRan.station (c : CallRan o s n call m next seen entries calls items g r step)
    (polls : call.isPoll = true) (ethernet : s.medium = .Ethernet)
    (plain : ∀ f ∈ g.got.map Prod.snd ++ step.read, ¬ Redirects f)
    (owes : ∀ {turn : p.TransportTurn} {dev : p.D} {part : List (PublicObservation p)} {at_ : PublicModel p},
      TurnStarts after.ifaceState turn → part <+: seen → m.Follows part at_ →
      PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_ → InsideSettled turn.iface.stack →
      ∀ {plan ready}, tx.Stack.prepare_lower p.link.mem p.ip.mem turn.iface.stack = ok (some (.Ip plan), ready) →
        IpLayerTop.NextOwed (StackEffect.Tx.ipMem p.ip) ready.ip fun f => f.nextHop.length = 4 →
          Front (liveAddrs4 turn.iface.stack.ip) (lastOwn at_.ipLog) f ∧ HopRight g step (liveAddrs4 turn.iface.stack.ip) f)
    {sent : List (List U8)} {frame : List U8} {later : List (List U8)} (wrote : step.wrote = sent ++ frame :: later)
    (ipv4 : word frame 12 = 0x0800) (own : long frame 26 ∈ (heldBy step.addressing false).map Prod.fst) :
    RightStation g step sent frame := by
  obtain ⟨rows, listed, steps⟩ := c.ordered.valid.ipSteps
  obtain ⟨_, _, _, _, walk⟩ := PublicCall.walked call listed
  have went := steps_wrote listed c.ran
  rw [wrote, stepsWriting, List.flatMap_map] at went
  obtain ⟨a, row, b, by_, rfl, one, ⟨_, _, by_wrote, rfl⟩, before_⟩ := flat_split (fun row inside => by
    simpa [ipCallsFraming] using (List.length_filter_le ..).trans (walk.1.single row.step (List.mem_map_of_mem inside))) went
  have inside : row ∈ a ++ row :: b := by simp
  obtain ⟨by_, among, rfl⟩ := List.mem_map.mp (one ▸ List.mem_singleton.mpr rfl : by_ ∈ _)
  have left := c.left_after (c.stood.with_.holds.medium ▸ ethernet) listed steps.models rfl
    (by rw [stepsWriting, List.flatMap_map]; exact before_)
  rw [← steps.models.sent_before] at left
  obtain ⟨stands, part, _, within, follows, -⟩ := rows_stand steps.models row inside
  have first := (List.prefix_append ..).trans within
  have medium : row.before.base.medium = .Ethernet := by
    rw [follows.base, ← c.stood.with_.holds.medium]; exact ethernet
  rcases by_wrote.lower_or_turn with ⟨turn, _, kind, made⟩ | ⟨turn, kind⟩
  · have states : row.step.kind.states = some turn := by rw [kind]; rfl
    have starts := listed.turn_starts (List.mem_map_of_mem inside) states
    obtain ⟨_, at_⟩ := stands.starts turn states
    exact LowerProduced.station made (by simp [ipCallsWriting, IpOp.writes_of_frames by_wrote.1]) at_.lower.called
      (at_.lower.medium.trans medium) (c.settings polls starts at_)
      (fun _ member live => c.heard listed inside first follows states (at_.row_named medium member live)) left
      (owes starts first follows at_ (stands.settled turn kind)) ipv4 own c.stood.with_.settings.given.single
  · have states := IpStepKind.states_of_turn kind
    obtain ⟨_, _, _, _, -, -, frame⟩ := stands.frame kind by_wrote
    obtain ⟨_, at_⟩ := stands.starts turn states
    obtain ⟨-, clock, link, -⟩ := stands.transport turn kind
    have starts := listed.turn_starts (List.mem_map_of_mem inside) states
    obtain ⟨_, called⟩ := at_.lower.called.told
    obtain ⟨_, clocked, now, -⟩ := c.ran.shown.device
    obtain rfl : after.ifaceState.now = _ := Library.ok_inj clocked
    have ticks := StackAcceptJoin.last_now_eq_msOf at_.lower.maxTime at_.lower.timeRead
    rw [show turn.iface.now = after.ifaceState.now from congrArg (·.2.2) starts.apart, ← now] at ticks
    have soon : step.now.toNat / 1000 < U64.max - 1 := by rw [now]; scalar_tac
    rw [msOf, Nat.min_eq_left soon.le] at ticks
    rw [row.before.base.linkRel, medium] at link
    exact frame.station at_ (at_.lower.medium.trans medium)
      (PublicReached.no_redirect at_ medium fun _ there =>
        plain _ (c.stood.stations.named.came_inside c.ordered c.ran c.stood.with_.settings.limit first follows there))
      clock.1 (c.settings polls starts at_) ticks (by omega) called
      (fun _ member live => c.heard listed inside first follows states (row_named link member live)) ipv4 own
      c.stood.with_.settings.given.single _

#print axioms CallRan.left
#print axioms CallRan.station

end StackAccept
