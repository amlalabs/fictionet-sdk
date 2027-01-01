import StackProofs.Top.Glue.PollPublicPollJoinReceiving
import StackProofs.Top.Glue.PollPublicPollJoinLinkArp
import StackProofs.Top.Glue.PollPublicPollJoinLinkPlaced
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicPollJoinTimed

/-! # Link's reached ARP record in the joined layers
Each operation carries the record at the very Link suffix that its law selected.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin (linkApi)
open LinkLayerForm (LinkConfigEv LinkArpRecord LinkPlacesForHeard LinkPlacesHeard)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {T : U64} {takes : Prop}

private abbrev PlainPublicLinkSince (m : PublicModel p) (T : U64) : p.link.State → List PollLinkEv → Prop :=
  LayerTimed (LinkLeftNormalFrom m.base.medium m.base.linkCfg m.base.link.r₁ m.base.link.Rel₁ m.linkLog) m.linkRules T m.linkLog m.linkEvents

private theorem plainLink_lawful : Lawful p.link.takes linkApi (_root_.Link.Calls.linkMaxFrameFor m.base.mtu) (fun _ _ => True)
    RfcFormIpReading.ipBack (PlainPublicLinkSince m T) _root_.Link.Calls.linkSized
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T) (fun _ _ => False) (evidenceOk none) :=
  StackGlue.Poll.MeetsRfc.lawful_timed (m.base.leftNormalLinkPack m.linkLog).m₁ T _ _

private theorem plainLink_answers : Answers p.link.takes RfcFormIpReading.ipBack (PlainPublicLinkSince m T) (fun now => now = T)
    (evidenceOk none) :=
  StackGlue.Poll.MeetsRfc.answers_timed (m.base.leftNormalLinkPack m.linkLog).m₁ T _ _

/-- Link where a step began at `m`, with its ARP record. `takes` says that the step only receives. -/
abbrev PublicLinkSince (m : PublicModel p) (T : U64) (takes : Prop) :
    p.link.State → List PollLinkEv → Prop :=
  LayerTimed (fun s l h => LinkLeftNormalFrom m.base.medium m.base.linkCfg m.base.link.r₁ m.base.link.Rel₁ m.linkLog s l h ∧
    LinkArpAt m.base s l ∧ (takes → LinkPlaced m l)) m.linkRules T m.linkLog m.linkEvents

private theorem PublicLinkSince.plain {s : p.link.State} {h : List PollLinkEv}
    (live : PublicLinkSince m T takes s h) : PlainPublicLinkSince m T s h := by
  obtain ⟨l, ⟨rel, _⟩, stamped⟩ := live
  exact ⟨l, rel, stamped⟩

private theorem PlainPublicLinkSince.of_bare {s : p.link.State} {h : List PollLinkEv}
    (live : PlainPublicLinkSince m T s h) (bare : m.base.medium ≠ .Ethernet) :
    PublicLinkSince m T takes s h := by
  obtain ⟨l, rel, stamped⟩ := live
  exact ⟨l, ⟨rel, fun eth => (bare eth).elim, fun _ eth => (bare eth).elim⟩, stamped⟩

private theorem PublicBase.link_frame_fits (base : PublicBase p)
    {s : p.link.State} {g : List LinkConfigEv} {h : List PollLinkEv}
    (eth : base.medium = .Ethernet) (rel : base.link.Rel₁ s g h)
    (frame : fictionet_interface_frames.Wire (Slice U8)) : frame.bytes.length ≤ s.receive_limit.val := by
  rw [base.linkRel, eth] at rel
  unfold configuredLinkLogRelForMedium at rel
  dsimp only at rel
  split at rel
  all_goals
    rw [rel.2]
    exact LinkLayerTop.frame_fits_unlimited frame

private theorem PublicLinkSince.append {l es : List LinkConfigEv}
    {s : p.link.State} {h tail : List PollLinkEv}
    (clock : Stamped m.linkRules m.linkLog T (m.linkLog ++ l))
    (earlier : EventTailFrom LinkEvNormal m.linkLog (m.linkLog ++ l))
    (rel : m.base.link.Rel₁ s (m.linkLog ++ l ++ es) (m.linkEvents ++ h ++ tail))
    (normal : ∀ e ∈ es, LinkEvNormal e)
    (left : LinkLeftOnly m.base.medium m.base.linkCfg m.base.link.r₁ (m.linkLog ++ l ++ es) (m.linkEvents ++ h ++ tail))
    (time : Stamped m.linkRules (m.linkLog ++ l) T (m.linkLog ++ l ++ es))
    (arp : LinkArpAt m.base s (m.linkLog ++ l ++ es))
    (placed : takes → LinkPlaced m (m.linkLog ++ l ++ es)) :
    PublicLinkSince m T takes s (h ++ tail) := by
  refine ⟨l ++ es, ?_, ?_⟩
  · simp only [← List.append_assoc]
    exact ⟨⟨⟨rel, earlier.append normal⟩, left⟩, arp, placed⟩
  · simpa only [List.append_assoc] using clock.trans time

private theorem PublicLinkSince.arrival {s : p.link.State} {h : List PollLinkEv}
    (b : fictionet_interface_frames.Wire (Slice U8)) (live : PublicLinkSince m T takes s h) :
    ∃ a next, p.link.takes.arrive s T b = ok (a, next) ∧
      ((PublicLinkSince m T takes next (h ++ .below b :: answer a) ∧
        (∀ x, a = .Up x → ∀ why, RfcFormIpReading.ipBack why x → ∃ out, p.link.takes.refused next T why = ok out ∧
          PublicLinkSince m T takes out (h ++ [.below b, .up (.record x), .above (.refusal why)]))) ∨
      (a = .Done ∧ PublicLinkSince m T takes next (h ++ [.offered b]))) := by
  by_cases eth : m.base.medium = .Ethernet
  · obtain ⟨l, ⟨⟨⟨before, normal⟩, left⟩, arp, placed⟩, clock⟩ := live
    obtain ⟨a, next, ran, _, _⟩ := (m.base.leftNormalLinkPack m.linkLog).m₁.arrive T b
      ⟨⟨before, normal⟩, left⟩
    have noHeld : a ≠ .Held := fun held => LinkLayerTop.arrive_ne_held b (held ▸ ran)
    rcases m.base.arrive_arp_record eth before (m.base.link_frame_fits eth before b) (arp eth).1 ran noHeld
        (arp eth).2 with took | offered
    · obtain ⟨es, after, time, events, record, places, refuses⟩ := took
      have left' := left.append (more := es) (added := .below b :: answer a) (by simp)
      have arped := arp.step _ before after time (fun _ => record)
      have placed' := fun is => (placed is).append places
      refine ⟨a, next, ran, .inl ⟨PublicLinkSince.append clock normal after events left' time arped placed', ?_⟩⟩
      intro packet up why _
      obtain ⟨out, tail, refused, returned, times, more, preserved, places⟩ := refuses packet up why
      have end_ := arp.step _ before returned times (fun _ => preserved)
      have kept := left'.append (more := tail) (added := [.above (.refusal why)]) (by simp)
      subst a
      have step : PublicLinkSince m T takes out (h ++ [.below b, .up (.record packet), .above (.refusal why)]) := by
        apply PublicLinkSince.append (es := es ++ tail) clock normal
        · simpa [List.append_assoc, answer] using returned
        · intro ev member
          exact (List.mem_append.mp member).elim (events ev) (more ev)
        · simpa [List.append_assoc, answer] using kept
        · simpa only [List.append_assoc] using times
        · simpa only [List.append_assoc] using end_
        · exact fun is => by simpa only [List.append_assoc] using (placed' is).append places
      exact ⟨out, refused, step⟩
    · obtain ⟨done, es, after, time, events, record, places, kept⟩ := offered
      have arped := arp.step _ before after time (fun _ => record)
      exact ⟨a, next, ran, .inr ⟨done,
        PublicLinkSince.append clock normal after events (kept left) time arped
          fun is => (placed is).append places⟩⟩
  · obtain ⟨l, old, clock⟩ := live.plain
    obtain ⟨a, next, ran, _, result⟩ := (m.base.leftNormalLinkPack m.linkLog).m₁.arrive T b old
    have present : a ≠ .Held := fun ha => LinkLayerTop.arrive_ne_held b (ha ▸ ran)
    rcases result with ⟨es, read, at_, time, _, _⟩ | ⟨done, _, _, es, read, at_, time⟩
    · refine ⟨a, next, ran, .inl ⟨PlainPublicLinkSince.of_bare (LayerTimed.grow clock (read present) at_ time) eth, ?_⟩⟩
      intro packet up why reason
      obtain ⟨out, refused, kept⟩ := (plainLink_answers (m := m) (T := T)).refused T rfl b packet why trivial
        live.plain (up ▸ ran) reason
      exact ⟨out, refused, kept.of_bare eth⟩
    · exact ⟨a, next, ran, .inr ⟨done, PlainPublicLinkSince.of_bare (LayerTimed.grow clock read at_ time) eth⟩⟩

private theorem PublicLinkSince.pull_record {s : p.link.State} {h : List PollLinkEv}
    (live : PublicLinkSince m T takes s h) :
    ∃ answer_ next, p.link.takes.pull s T = ok (answer_, next) ∧
      PublicLinkSince m T takes next (h ++ pulled answer_) ∧
      (∀ x, answer_ = .Up x → ∀ why, RfcFormIpReading.ipBack why x → ∃ out, p.link.takes.refused next T why = ok out ∧
        PublicLinkSince m T takes out (h ++ [.up (.record x), .above (.refusal why)])) := by
  by_cases eth : m.base.medium = .Ethernet
  · obtain ⟨l, ⟨⟨⟨before, normal⟩, left⟩, arp, placed⟩, clock⟩ := live
    obtain ⟨answer_, next, es, ran, after, stamp, events, keeps, places, refuses⟩ :=
      m.base.pull_arp_record T eth before (arp eth).1 (arp eth).2
    have left' := left.append (more := es) (added := pulled answer_) (by intro frame; cases answer_ <;> simp [pulled])
    have arped := arp.step _ before after stamp (fun _ => keeps)
    have placed' := fun is => (placed is).append places
    refine ⟨answer_, next, ran, PublicLinkSince.append clock normal after events left' stamp arped placed', ?_⟩
    intro notice up why _
    obtain ⟨out, tail, called, returned, times, more, kept, places⟩ := refuses notice up why
    have end_ := arp.step _ before returned times (fun _ => kept)
    have left'' := left'.append (more := tail) (added := [.above (.refusal why)]) (by simp)
    subst answer_
    refine ⟨out, called, PublicLinkSince.append (es := es ++ tail) clock normal ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simpa [List.append_assoc, pulled] using returned
    · intro ev member
      exact (List.mem_append.mp member).elim (events ev) (more ev)
    · simpa [List.append_assoc, pulled] using left''
    · simpa only [List.append_assoc] using times
    · simpa only [List.append_assoc] using end_
    · exact fun is => by simpa only [List.append_assoc] using (placed' is).append places
  · obtain ⟨answer_, next, ran, stayed⟩ := (plainLink_lawful (m := m) (T := T)).pull T rfl live.plain
    refine ⟨answer_, next, ran, stayed.of_bare eth, fun x up why reason => ?_⟩
    obtain ⟨out, called, kept⟩ := (plainLink_answers (m := m) (T := T)).pulled T rfl x why live.plain (up ▸ ran) reason
    exact ⟨out, called, kept.of_bare eth⟩

private theorem PublicLinkSince.grow {l es : List LinkConfigEv}
    {s : p.link.State} {h tail : List PollLinkEv}
    (clock : Stamped m.linkRules m.linkLog T (m.linkLog ++ l))
    (earlier : EventTailFrom LinkEvNormal m.linkLog (m.linkLog ++ l))
    (rel : LinkLeftNormalFrom m.base.medium m.base.linkCfg m.base.link.r₁ m.base.link.Rel₁ (m.linkLog ++ l)
      s (m.linkLog ++ l ++ es) (m.linkEvents ++ h ++ tail))
    (time : Stamped m.linkRules (m.linkLog ++ l) T (m.linkLog ++ l ++ es))
    (arp : LinkArpAt m.base s (m.linkLog ++ l ++ es)) :
    PublicLinkSince m T False s (h ++ tail) := by
  exact PublicLinkSince.append clock earlier rel.1.1 rel.1.2.extract rel.2 time arp False.elim

private theorem PublicLinkSince.grow_two {l es tail : List LinkConfigEv}
    {s : p.link.State} {h suffix : List PollLinkEv}
    (clock : Stamped m.linkRules m.linkLog T (m.linkLog ++ l))
    (earlier : EventTailFrom LinkEvNormal m.linkLog (m.linkLog ++ l))
    (rel : LinkLeftNormalFrom m.base.medium m.base.linkCfg m.base.link.r₁ m.base.link.Rel₁ (m.linkLog ++ l)
      s (m.linkLog ++ l ++ es ++ tail) (m.linkEvents ++ h ++ suffix))
    (time : Stamped m.linkRules (m.linkLog ++ l) T (m.linkLog ++ l ++ es ++ tail))
    (arp : LinkArpAt m.base s (m.linkLog ++ l ++ es ++ tail)) :
    PublicLinkSince m T False s (h ++ suffix) := by
  apply PublicLinkSince.grow (es := es ++ tail) clock earlier
  · simpa only [List.append_assoc] using rel
  · simpa only [List.append_assoc] using time
  · simpa only [List.append_assoc] using arp

private theorem EventTailFrom.last_two {P : LinkConfigEv → Prop} {g es tail : List LinkConfigEv}
    (kept : EventTailFrom P g (g ++ es ++ tail)) : ∀ e ∈ tail, P e := by
  have more : EventTailFrom P g (g ++ (es ++ tail)) := by simpa only [List.append_assoc] using kept
  exact fun e member => more.extract e (List.mem_append_right _ member)

/-- A frame taken, whether or not the step takes only that. -/
private theorem publicLink_arrive {s : p.link.State} {h : List PollLinkEv} (now : U64) (time : now = T)
    (b : fictionet_interface_frames.Wire (Slice U8)) (_ : evidenceOk none b) (live : PublicLinkSince m T takes s h) :
    ∃ a next, p.link.takes.arrive s now b = ok (a, next) ∧ Hands (fun _ _ => True) b a ∧
      ((∃ ls : List (Told _ _ _), (a ≠ .Held → PublicLinkSince m T takes next (h ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn p.link.takes RfcFormIpReading.ipBack (PublicLinkSince m T takes) next
            (h ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ PublicLinkSince m T takes next (h ++ [.offered b]))) := by
  subst time
  obtain ⟨a, next, ran, kept | offered⟩ := live.arrival b
  · refine ⟨a, next, ran, by cases a <;> trivial, .inl ⟨[], fun _ => ?_, fun held => ?_⟩⟩
    · simpa only [List.map_nil, List.append_nil] using kept.1
    · exact (LinkLayerTop.arrive_ne_held b (held ▸ ran)).elim
  · exact ⟨a, next, ran, by cases a <;> trivial, .inr offered⟩

private theorem publicLink_pull {s : p.link.State} {h : List PollLinkEv} (now : U64) (time : now = T)
    (live : PublicLinkSince m T takes s h) :
    ∃ answer_ next, p.link.takes.pull s now = ok (answer_, next) ∧ PublicLinkSince m T takes next (h ++ pulled answer_) := by
  subst time
  obtain ⟨answer_, next, ran, kept, _⟩ := live.pull_record
  exact ⟨answer_, next, ran, kept⟩

/-- Link in a step that only receives. -/
theorem publicLink_receiving : Lawful (receiving p.link.takes) linkApi.noCalls (_root_.Link.Calls.linkMaxFrameFor m.base.mtu)
    (fun _ _ => True) RfcFormIpReading.ipBack (PublicLinkSince m T takes) _root_.Link.Calls.linkSized
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T) (fun _ _ => False) (evidenceOk none)
    (some fun _ => False) :=
  receiving_lawful publicLink_arrive publicLink_pull

/-- Link operations keep the ARP record at the suffix used by the joined call. -/
theorem publicLink_lawful : Lawful p.link.takes linkApi (_root_.Link.Calls.linkMaxFrameFor m.base.mtu)
    (fun _ _ => True) RfcFormIpReading.ipBack (PublicLinkSince m T False) _root_.Link.Calls.linkSized
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T) (fun _ _ => False) (evidenceOk none) where
  arrive := publicLink_arrive
  pull := publicLink_pull
  call := by
    rintro s h now same q allowed ⟨l, ⟨⟨⟨before, earlier⟩, left⟩, arp, -⟩, clock⟩
    subst now
    obtain ⟨answer_, next, es, run, after, at_, on⟩ :=
      (m.base.leftNormalLinkPack (m.linkLog ++ l)).m₁.call T q allowed ⟨⟨before, .refl⟩, left⟩
    have time := (Stamped.refl _ _).grow at_ on
    have carries := arp.step _ before after.1.1 time (fun eth =>
      m.base.call_arp_record eth before after.1.1 after.1.2.extract run
        (m.base.arp_clock_lt_of_stamped eth before after.1.1 (arp eth).1 time) (arp eth).2)
    exact ⟨answer_, next, run, PublicLinkSince.grow clock earlier after time carries⟩
  header := by
    rintro s h rq ⟨l, ⟨⟨⟨before, earlier⟩, left⟩, initial, -⟩, clock⟩
    obtain ⟨offer, prepared, ran, returned, stable, wrapped, _, never⟩ :=
      (m.base.leftNormalLinkPack (m.linkLog ++ l)).m₁.header rq ⟨⟨before, .refl⟩, left⟩
    have nextRecord (eth : m.base.medium = .Ethernet) :
        LinkArpRecord m.base.linkCfg prepared (m.linkLog ++ l) := by
      simpa only [List.append_nil] using m.base.header_arp_record (es := []) (tail := [])
        before (by simpa only [List.append_nil] using returned.1.1) ran (by simp) (by simp) (initial eth).2
    have held : LinkArpAt m.base prepared (m.linkLog ++ l) := initial.step _ before returned.1.1
      (Stamped.refl (r := m.linkRules) (m.linkLog ++ l) T) nextRecord
    refine ⟨offer, prepared, ran, ⟨l, ⟨⟨⟨returned.1.1, earlier⟩, returned.2⟩, held, False.elim⟩, clock⟩, stable, ?_, ?_⟩
    · intro hd selected
      obtain ⟨size, least, wrap, refused⟩ := wrapped hd selected
      refine ⟨size, least, ?_, ?_⟩
      · intro time same out length sized
        subst time
        obtain ⟨next, wire, es, native, wireLen, rest, padded, reached, at_, on⟩ := wrap T out length sized
        have stamps := (Stamped.refl (r := m.linkRules) (m.linkLog ++ l) T).grow at_ on
        have arp := held.step _ returned.1.1 reached.1.1 stamps (fun eth =>
          m.base.wrap_arp_record eth returned.1.1 reached.1.1 reached.1.2.extract native
            (m.base.arp_clock_lt_of_stamped eth returned.1.1 reached.1.1 (held eth).1 stamps) (held eth).2)
        exact ⟨next, wire, native, wireLen, rest, padded, PublicLinkSince.grow clock earlier reached stamps arp⟩
      · intro why sent
        obtain ⟨reason, native, returns⟩ := refused why sent
        refine ⟨reason, native, ?_⟩
        intro time same
        subst time
        obtain ⟨es, reached, at_, on⟩ := returns T
        have stamps := (Stamped.refl (r := m.linkRules) (m.linkLog ++ l) T).grow at_ on
        have arp : LinkArpAt m.base prepared (m.linkLog ++ l ++ es) := fun eth =>
          ⟨(held eth).1, m.base.header_arp_record returned.1.1 reached.1.1 stable
            reached.1.2.extract (by simp) (held eth).2⟩
        exact PublicLinkSince.grow clock earlier reached stamps arp
    · intro why impossible time same
      subst time
      obtain ⟨es, reached, at_, on⟩ := never why impossible T
      have stamps := (Stamped.refl (r := m.linkRules) (m.linkLog ++ l) T).grow at_ on
      have arp : LinkArpAt m.base prepared (m.linkLog ++ l ++ es) := fun eth =>
        ⟨(held eth).1, m.base.header_arp_record returned.1.1 reached.1.1 stable
          reached.1.2.extract (by simp) (held eth).2⟩
      exact PublicLinkSince.grow clock earlier reached stamps arp
  want := by
    rintro s h now same rq live
    subst now
    by_cases eth : m.base.medium = .Ethernet
    · obtain ⟨l, ⟨⟨⟨before, earlier⟩, left⟩, arp, -⟩, clock⟩ := live
      obtain ⟨next, _, ran, _, _, _⟩ := (m.base.leftNormalLinkPack (m.linkLog ++ l)).m₁.want T rq
        ⟨⟨before, .refl⟩, left⟩
      obtain ⟨es, after, time, normal, kept⟩ := m.base.want_arp_record eth before (arp eth).1 ran (arp eth).2
      have reached := arp.step _ before after time (fun _ => kept)
      exact ⟨next, ran, by
      simpa only [List.append_nil] using PublicLinkSince.append (tail := []) clock earlier
        (by simpa only [List.append_nil] using after) normal
        (by simpa only [List.append_nil] using left.append_log (more := es)) time reached False.elim⟩
    · obtain ⟨next, ran, after⟩ := (plainLink_lawful (m := m) (T := T)).want T rfl rq live.plain
      exact ⟨next, ran, after.of_bare eth⟩
  prepare := by
    rintro s h now same ⟨l, ⟨⟨⟨before, earlier⟩, left⟩, arp, -⟩, clock⟩
    subst now
    obtain ⟨offer, ready, es, run, rel, att, offers, idle⟩ :=
      (m.base.leftNormalLinkPack (m.linkLog ++ l)).m₁.prepare T ⟨⟨before, .refl⟩, left⟩
    have localTime := (Stamped.refl (r := m.linkRules) (m.linkLog ++ l) T).prepared att
      (fun hd eq => (offers hd eq).2.2.1) (fun eq => (idle eq).1)
    have after : LinkArpAt m.base ready (m.linkLog ++ l ++ es) :=
      arp.step _ before rel.1.1 localTime (fun eth =>
        m.base.prepare_arp_record eth before rel.1.1 rel.1.2.extract run
          (m.base.arp_clock_lt_of_stamped eth before rel.1.1 (arp eth).1 localTime) (arp eth).2)
    have atReady : PublicLinkSince m T False ready h := by
      have read : LinkLeftNormalFrom m.base.medium m.base.linkCfg m.base.link.r₁ m.base.link.Rel₁ (m.linkLog ++ l)
         ready (m.linkLog ++ l ++ es) (m.linkEvents ++ h ++ []) := by
        rw [List.append_nil]
        exact rel
      simpa only [List.append_nil] using PublicLinkSince.grow clock earlier read localTime after
    refine ⟨offer, ready, h, run, .refl h, atReady, ?_⟩
    intro hd chosen
    obtain ⟨bound, sized, _, emit, unsent, defer⟩ := offers hd chosen
    refine ⟨bound, sized, ?_, ?_, ?_⟩
    · intro buf size
      obtain ⟨next, wire, tail, native, length, reached, at_, on⟩ := emit buf size
      have time := (Stamped.refl _ _).grow at_ on
      have kept := after.step _ rel.1.1 reached.1.1 time (fun eth =>
        m.base.emit_arp_record eth rel.1.1 reached.1.1
          reached.1.2.last_two
          native (m.base.arp_clock_lt_of_stamped eth rel.1.1 reached.1.1 (after eth).1 time) (after eth).2)
      exact ⟨next, wire, native, length, PublicLinkSince.grow_two clock earlier reached
        (localTime.trans time) kept⟩
    · intro why
      obtain ⟨next, tail, native, reached, at_, on⟩ := unsent why
      have time := (Stamped.refl _ _).grow at_ on
      have kept := after.step _ rel.1.1 reached.1.1 time (fun eth =>
        m.base.unsent_arp_record eth rel.1.1 reached.1.1
          reached.1.2.last_two (by simp)
          native (m.base.arp_clock_lt_of_stamped eth rel.1.1 reached.1.1 (after eth).1 time) (after eth).2)
      exact ⟨next, native, PublicLinkSince.grow_two clock earlier reached (localTime.trans time) kept⟩
    · obtain ⟨next, tail, native, ⟨reached, _⟩, at_, on⟩ := defer
      have time := (Stamped.refl _ _).grow at_ on
      have kept := after.step _ rel.1.1 reached.1.1 time (fun eth =>
        m.base.deferred_arp_record eth rel.1.1 reached.1.1
          reached.1.2.last_two (by simp)
          native (m.base.arp_clock_lt_of_stamped eth rel.1.1 reached.1.1 (after eth).1 time) (after eth).2)
      exact ⟨next, native, PublicLinkSince.grow_two clock earlier reached (localTime.trans time) kept⟩
  unblocked := by
    rintro s h ⟨l, ⟨rel, arp, -⟩, time⟩
    obtain ⟨next, run, kept⟩ := (m.base.leftNormalLinkPack m.linkLog).m₁.unblocked rel
    obtain ⟨rows, clock⟩ := LinkLayerTop.unblocked_keeps_arp_rows run
    exact ⟨next, run, l, ⟨kept, fun eth => ⟨clock.symm ▸ (arp eth).1, (arp eth).2.of_rows rows clock⟩, False.elim⟩, time⟩
  wake := by
    intro s h live
    exact (plainLink_lawful (m := m) (T := T)).wake live.plain

/-- An actual refusal is recorded on the suffix of its own arrival or pull. -/
theorem publicLink_answers : Answers p.link.takes RfcFormIpReading.ipBack (PublicLinkSince m T takes)
    (fun now => now = T) (evidenceOk none) where
  refused := by
    rintro s h next now same frame packet why _ live run reason
    subst now
    obtain ⟨answer_, out, native, result⟩ := live.arrival frame
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans native)
    rcases result with ⟨_, refused⟩ | ⟨no, _⟩
    · exact refused packet rfl why reason
    · cases no
  pulled := by
    rintro s h next now same notice why live run reason
    subst now
    obtain ⟨answer_, out, native, _, refused⟩ := live.pull_record
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans native)
    exact refused notice rfl why reason

#print axioms publicLink_lawful
#print axioms publicLink_answers

#print axioms PublicLinkSince.arrival
#print axioms PublicLinkSince.pull_record

end StackGlue.Poll
