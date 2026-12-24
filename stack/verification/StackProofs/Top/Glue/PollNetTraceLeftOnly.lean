import StackProofs.Top.Glue.PollNetTraceStepQuietLink
import LinkLayer.Top.LeftRules

/-! # Packets a layer leaves alone, and Link's form with that clause

`LeftOnlyAt` says that every packet a layer was given and left alone is one its rules let it leave,
and `busy` held of its record at that moment. It has the same definition as `StackAccept.LeftOnly`.

For Link (`LinkLeftOnly`), `busy` is that the rules are not finished. Every call of Link except
`arrive` leaves no frame alone; `arrive` on Ethernet leaves a frame alone only while frames of the
link's own wait (`LinkConfigRel.not_finished`, `DisabledV6EthConfigRel.not_finished`), and on bare IP
never (`BareIpConfigRel.nothing_to_prepare`, `BareIpConfigRel.nothing_held_back`).
`PublicBase.leftNormalLinkPack` packages this into the Link bundle used inside a poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin
open StackDriven.Prepare (linkTakes)
open LinkLayerForm LinkLayerState
open LinkReceiveLimit (Unlimited)
open LinkLayerTop (arrive_keeps_receive_limit refused_keeps_receive_limit)

set_option autoImplicit false

namespace StackGlue.Poll

section Generic

variable {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {busy : List E → B → Prop}

/-- Every packet a layer was given and left alone is one its rules let it leave, and `busy`
held of its record at that moment. -/
def LeftOnlyAt (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (busy : List E → B → Prop)
    (log : List E) (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∀ before b after, events = before ++ .offered b :: after →
    ∃ done later, log = done ++ later ∧ Kept r rd done before ∧
      r.controlOnly done (rd.below (downs before) (.record b)) ∧ busy done (rd.below (downs before) (.record b))

/-- With nothing passed, no packet was left alone. -/
theorem leftOnlyAt_nil (log : List E) : LeftOnlyAt r rd busy log ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  intro before b after eq
  cases before <;> cases eq

/-- The log grows, and what passed since holds no packet left alone. -/
theorem LeftOnlyAt.append {log more : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnlyAt r rd busy log events) (taken : ∀ b, .offered b ∉ added) :
    LeftOnlyAt r rd busy (log ++ more) (events ++ added) := by
  intro before b after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · exact (taken b (by rw [later]; simp)).elim
  · cases rest with
    | nil =>
      have here : added = .offered b :: after := later.symm
      exact (taken b (by rw [here]; simp)).elim
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      obtain ⟨done, since, split, kept, control, held⟩ := left before b rest earlier
      exact ⟨done, since ++ more, by rw [split, List.append_assoc], kept, control, held⟩

/-- The log grows while what crossed stays as it was. -/
theorem LeftOnlyAt.append_log {log more : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnlyAt r rd busy log events) :
    LeftOnlyAt r rd busy (log ++ more) events := by
  simpa using left.append (more := more) (added := []) (fun _ h => nomatch h)

/-- One packet more is left alone, at a log whose rules were kept, when the rules let it be left
and the layer was busy. -/
theorem LeftOnlyAt.offered {log more : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (left : LeftOnlyAt r rd busy log events) (kept : Kept r rd log events)
    (control : r.controlOnly log (rd.below (downs events) (.record b)))
    (held : busy log (rd.below (downs events) (.record b))) :
    LeftOnlyAt r rd busy (log ++ more) (events ++ [.offered b]) := by
  intro before b' after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      exact ⟨log, more, rfl, by simpa using kept, by simpa using control, by simpa using held⟩
    | cons first rest =>
      obtain ⟨-, empty⟩ := List.cons.inj later
      cases rest <;> cases empty
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      rw [List.append_nil] at earlier
      subst earlier
      exact ⟨log, more, rfl, kept, control, held⟩
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      obtain ⟨done, since, split, kept', control', held'⟩ := left before b' rest earlier
      exact ⟨done, since ++ more, by rw [split, List.append_assoc], kept', control', held'⟩

/-- Dropping a trailing `.offered` marker leaves `Kept` intact. -/
theorem kept_of_offered {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (kept : Kept r rd l (h ++ [.offered b])) : Kept r rd l h where
  allowed := kept.allowed
  below := by simpa [tookBelow_append, tookBelow] using kept.below
  above := by simpa [tookAbove_append, tookAbove] using kept.above
  up := by
    have up := kept.up
    rw [ups_append, show ups [(.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N)] = [] from rfl, List.append_nil] at up
    exact up
  down := by
    have down := kept.down
    rw [downs_append, show downs [(.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N)] = [] from rfl, List.append_nil] at down
    exact down

end Generic

/-- Link's `LeftOnly` clause: every frame Link left alone is a control frame left while Link's
rules were not finished. -/
abbrev LinkLeftOnly (r : Rfc LinkConfigEv _root_.Link.Calls.Below _root_.Link.Calls.Up
    _root_.Link.Calls.Above _root_.Link.Calls.Down)
    (log : List LinkConfigEv) (events : List PollLinkEv) : Prop :=
  LeftOnlyAt r _root_.Link.Calls.linkReading (fun l _ => ¬ r.Finished l) log events

/-- Normal-tail Link relation together with `LinkLeftOnly`. -/
abbrev LinkLeftNormalFrom (r : Rfc LinkConfigEv _root_.Link.Calls.Below _root_.Link.Calls.Up
    _root_.Link.Calls.Above _root_.Link.Calls.Down)
    (Rel : ArrayLink → List LinkConfigEv → List PollLinkEv → Prop) (l₀ : List LinkConfigEv) :
    ArrayLink → List LinkConfigEv → List PollLinkEv → Prop :=
  fun s l h => LinkNormalFrom Rel l₀ s l h ∧ LinkLeftOnly r l h

section Lift

private theorem no_offered_answer (a : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_frames.Device) (b : fictionet_interface_frames.Wire (Slice U8)) :
    ∀ x, (Ev.offered x : PollLinkEv) ∉ (.below b :: Machines.Calls.answer a) := by
  intro x mem
  cases a <;> simp [Machines.Calls.answer] at mem

private theorem no_offered_answer_refused (a : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_frames.Device) (b : fictionet_interface_frames.Wire (Slice U8))
    (why : fictionet_interface_packets.Taken) :
    ∀ x, (Ev.offered x : PollLinkEv) ∉ (.below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) := by
  intro x mem
  cases a <;> simp [Machines.Calls.answer] at mem

private theorem no_offered_pulled (p : layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))) :
    ∀ x, (Ev.offered x : PollLinkEv) ∉ Machines.Calls.pulled p := by
  intro x mem
  cases p <;> simp [Machines.Calls.pulled] at mem

/-- Lift any `MeetsRfc` for Link to also preserve `LinkLeftOnly`, given only the `arrive` step. -/
private theorem meetsRfc_with_leftOnly {c₀ : _root_.Link.Calls.Config} {bound : Nat}
    {Rel : ArrayLink → List LinkConfigEv → List PollLinkEv → Prop}
    {sized : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sizedDown : fictionet_interface_frames.Device → Nat → Prop}
    (meets : MeetsRfc linkTakes linkApi (linkConfigRfc c₀) _root_.Link.Calls.linkReading bound
      (fun _ _ => True) RfcFormIpReading.ipBack Rel sized sizedDown)
    (arriveLeft : ∀ {s l h} (now : U64) (b : fictionet_interface_frames.Wire (Slice U8)),
      Rel s l h → LinkLeftOnly (linkConfigRfc c₀) l h →
      ∃ a s', linkTakes.arrive s now b = ok (a, s') ∧ Hands (fun _ _ => True) b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
              LinkLeftOnly (linkConfigRfc c₀) (l ++ es) (h ++ .below b :: answer a)) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          (a = .Held → HeldThen linkTakes (linkConfigRfc c₀) RfcFormIpReading.ipBack
            (fun s l h => Rel s l h ∧ LinkLeftOnly (linkConfigRfc c₀) l h) s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why, RfcFormIpReading.ipBack why x → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
            (Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
              LinkLeftOnly (linkConfigRfc c₀) (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)])) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            OnTime (linkConfigRfc c₀) (l ++ es) es' ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare linkTakes s now ∨ HeldBack linkTakes s now) ∧
          (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (downs h) (.record b)) ∧
          ∃ es, (Rel s' (l ++ es) (h ++ [.offered b]) ∧
              LinkLeftOnly (linkConfigRfc c₀) (l ++ es) (h ++ [.offered b])) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now)))) :
    MeetsRfc linkTakes linkApi (linkConfigRfc c₀) _root_.Link.Calls.linkReading bound
      (fun _ _ => True) RfcFormIpReading.ipBack (fun s l h => Rel s l h ∧ LinkLeftOnly (linkConfigRfc c₀) l h)
      sized sizedDown where
  kept rel := meets.kept rel.1
  arrive now b rel := arriveLeft now b rel.1 rel.2
  call now q adm rel := by
    obtain ⟨x, s', es, ran, after, at_, on⟩ := meets.call now q adm rel.1
    exact ⟨x, s', es, ran, ⟨after, rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
  pull now rel := by
    obtain ⟨p, s', es, ran, after, at_, on, ref⟩ := meets.pull now rel.1
    refine ⟨p, s', es, ran, ⟨after, rel.2.append (no_offered_pulled p)⟩, at_, on, fun x up why back => ?_⟩
    obtain ⟨s'', es', refused, after', at', on'⟩ := ref x up why back
    exact ⟨s'', es', refused, ⟨after', by
      have h1 := rel.2.append (more := es ++ es') (added := [.up (.record x), .above (.refusal why)])
        (by intro _ mem; simp at mem)
      simpa [List.append_assoc] using h1⟩, at', on'⟩
  header rq rel := by
    obtain ⟨o, prepared, ran, after, again, answered, later, never⟩ := meets.header rq rel.1
    refine ⟨o, prepared, ran, ⟨after, rel.2⟩, again, fun hd given => ?_, later, fun f given now => ?_⟩
    · obtain ⟨len, least, wrap, ref⟩ := answered hd given
      refine ⟨len, least, fun now out fits sized => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, wrapped, same, kept, padded, after', at_, on⟩ := wrap now out fits sized
        exact ⟨s', out', es, wrapped, same, kept, padded,
          ⟨after', rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
      · obtain ⟨g, refused, each⟩ := ref f selected
        refine ⟨g, refused, fun now => ?_⟩
        obtain ⟨es, after', at_, on⟩ := each now
        exact ⟨es, ⟨after', rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
    · obtain ⟨es, after', at_, on⟩ := never f given now
      exact ⟨es, ⟨after', rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
  want now rq rel := by
    obtain ⟨s', es, ran, after, at_, on⟩ := meets.want now rq rel.1
    exact ⟨s', es, ran, ⟨after, rel.2.append_log⟩, at_, on⟩
  prepare now rel := by
    obtain ⟨o, s', es, ran, after, at_, answered, quiet⟩ := meets.prepare now rel.1
    refine ⟨o, s', es, ran, ⟨after, rel.2.append_log⟩, at_, fun hd given => ?_, quiet⟩
    obtain ⟨len, sized, on, emit, unsent, deferred⟩ := answered hd given
    refine ⟨len, sized, on, fun out room => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', emitted, length, after', at', on'⟩ := emit out room
      exact ⟨s'', out', es', emitted, length,
        ⟨after', (rel.2.append_log (more := es)).append (by intro _ mem; simp at mem)⟩, at', on'⟩
    · obtain ⟨s'', es', dropped, after', at', on'⟩ := unsent f
      exact ⟨s'', es', dropped,
        ⟨after', (rel.2.append_log (more := es)).append (by intro _ mem; simp at mem)⟩, at', on'⟩
    · obtain ⟨s'', es', marked, ⟨after', deferral⟩, at', on'⟩ := deferred
      exact ⟨s'', es', marked,
        ⟨⟨after', (rel.2.append_log (more := es)).append (by intro _ mem; simp at mem)⟩, deferral⟩, at', on'⟩
  unblocked rel := by
    obtain ⟨s', ran, after⟩ := meets.unblocked rel.1
    exact ⟨s', ran, after, rel.2⟩
  wake rel := meets.wake rel.1
  progress := by
    obtain ⟨rank, burst, taken, nothing, none_, wakes, emits, unsents⟩ := meets.progress
    exact ⟨rank, burst, fun now s' rel => taken now s' rel.1, fun now s' rel => nothing now s' rel.1,
      fun now s' rel => none_ now s' rel.1, fun now s' s'' w rel => wakes now s' s'' w rel.1,
      fun now hd s' out s'' out' rel => emits now hd s' out s'' out' rel.1,
      fun now hd s' f s'' rel => unsents now hd s' f s'' rel.1⟩

/-- Helper for the left-alone arm of `arrive`: append the log events, then record `.offered b`. -/
private theorem linkLeft_offered {c₀ : _root_.Link.Calls.Config} {l es : List LinkConfigEv} {h : List PollLinkEv}
    {b : fictionet_interface_frames.Wire (Slice U8)}
    (left : LinkLeftOnly (linkConfigRfc c₀) l h)
    (kept : Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l ++ es) (h ++ [.offered b]))
    (control : (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (downs h) (.record b)))
    (notDone : ¬ (linkConfigRfc c₀).Finished (l ++ es)) :
    LinkLeftOnly (linkConfigRfc c₀) (l ++ es) (h ++ [.offered b]) := by
  have h1 := left.append_log (more := es)
  have h2 := h1.offered (more := []) (kept_of_offered kept) control notDone
  simpa using h2

/-- Normal-tail `MeetsRfc` with `LinkLeftOnly` for every Link medium. -/
theorem configuredLinkRelForMedium_leftNormal_meets_rfc
    (cfg : _root_.Link.Calls.Config) (deviceMtu : U32) (hmtu : cfg.deviceMtu = deviceMtu.val)
    (medium : fictionet_layer_link.Medium) (l₀ : List LinkConfigEv) :
    MeetsRfc linkTakes linkApi (linkConfigRfc cfg)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack
      (LinkLeftNormalFrom (linkConfigRfc cfg) (configuredLinkRelForMedium cfg deviceMtu medium) l₀)
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  refine meetsRfc_with_leftOnly (configuredLinkRelForMedium_normal_meets_rfc cfg deviceMtu hmtu medium l₀) ?_
  intro s l h now b rel left
  have fits : b.bytes.length ≤ s.receive_limit.val := by
    have hmax : s.receive_limit = core.num.Usize.MAX := by
      cases medium with
      | Ip => exact rel.1.2
      | Ethernet =>
        by_cases h1280 : 1280 ≤ deviceMtu.val
        · simp [configuredLinkRelForMedium, h1280] at rel; exact rel.1.2
        · simp [configuredLinkRelForMedium, h1280] at rel; exact rel.1.2
    rw [hmax]
    exact Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max b.bytes)
  cases medium with
  | Ip =>
    obtain ⟨⟨bare, lim⟩, tail⟩ := rel
    obtain ⟨a, s', ran, hands, taken⟩ := (bareIpConfig_logsOwn cfg).arrive now b bare fits
    refine ⟨a, s', ran, hands, ?_⟩
    rcases taken with ⟨es, after, at_, on, ref, plain⟩ | ⟨_, owes, _⟩
    · refine .inl ⟨es, fun open_ => ⟨⟨⟨after open_, (arrive_keeps_receive_limit ran).trans lim⟩,
        tail.append (linkEvents_normal_of_no_setting plain)⟩, left.append (no_offered_answer a b)⟩,
        at_, on, fun held => absurd (held ▸ ran) (LinkEffect.arrive_ne_held Mem _ _ now b), fun x up why back => ?_⟩
      obtain ⟨s'', es', refused, after', at', on', plain'⟩ := ref x up why back
      refine ⟨s'', es', refused, ⟨⟨⟨after', (refused_keeps_receive_limit refused).trans ((arrive_keeps_receive_limit ran).trans lim)⟩,
        (tail.append (linkEvents_normal_of_no_setting plain)).append (linkEvents_normal_of_no_setting plain')⟩, ?_⟩,
        at', on'⟩
      simpa [List.append_assoc] using left.append (more := es ++ es') (no_offered_answer_refused a b why)
    · rcases owes with owes | held
      · exact absurd owes (bare.nothing_to_prepare now)
      · exact absurd held (bare.nothing_held_back now)
  | Ethernet =>
    by_cases h1280 : 1280 ≤ deviceMtu.val
    · have hrel : configuredLinkRelForMedium cfg deviceMtu .Ethernet = Unlimited (LinkConfigRel cfg) := by
        simp [configuredLinkRelForMedium, h1280]
      simp only [hrel] at rel ⊢
      obtain ⟨⟨eth, lim⟩, tail⟩ := rel
      obtain ⟨a, s', ran, hands, taken⟩ := linkConfigRel_arrive_spec now b eth fits
      refine ⟨a, s', ran, hands, ?_⟩
      rcases taken with ⟨es, after, at_, on, _, ref, plain⟩ | ⟨done, owes, waits, control, es, after, at_, on, plain⟩
      · refine .inl ⟨es, fun _ => ⟨⟨⟨after, (arrive_keeps_receive_limit ran).trans lim⟩,
          tail.append (linkEvents_normal_of_no_setting plain)⟩, left.append (no_offered_answer a b)⟩,
          at_, on, fun held => absurd (held ▸ ran) (LinkEffect.arrive_ne_held Mem _ _ now b), fun x up why back => ?_⟩
        obtain ⟨s'', es', refused, after', at', on', plain'⟩ := ref x up why back
        refine ⟨s'', es', refused, ⟨⟨⟨after', (refused_keeps_receive_limit refused).trans ((arrive_keeps_receive_limit ran).trans lim)⟩,
          (tail.append (linkEvents_normal_of_no_setting plain)).append (linkEvents_normal_of_no_setting plain')⟩, ?_⟩,
          at', on'⟩
        simpa [List.append_assoc] using left.append (more := es ++ es') (no_offered_answer_refused a b why)
      · exact .inr ⟨done, owes, control, es,
          ⟨⟨⟨after, (arrive_keeps_receive_limit ran).trans lim⟩, tail.append (linkEvents_normal_of_no_setting plain)⟩,
            linkLeft_offered left ((linkConfigRel_logsOwn cfg).kept after) control (after.not_finished waits)⟩,
          at_, on⟩
    · have hrel : configuredLinkRelForMedium cfg deviceMtu .Ethernet = Unlimited (DisabledV6EthConfigRel cfg) := by
        simp [configuredLinkRelForMedium, h1280]
      simp only [hrel] at rel ⊢
      obtain ⟨⟨eth, lim⟩, tail⟩ := rel
      obtain ⟨a, s', ran, hands, taken⟩ := disabledV6EthConfigRel_arrive now b eth fits
      refine ⟨a, s', ran, hands, ?_⟩
      rcases taken with ⟨es, after, at_, on, _, ref, plain⟩ | ⟨done, owes, waits, control, es, after, at_, on, plain⟩
      · refine .inl ⟨es, fun open_ => ⟨⟨⟨after open_, (arrive_keeps_receive_limit ran).trans lim⟩,
          tail.append (linkEvents_normal_of_no_setting plain)⟩, left.append (no_offered_answer a b)⟩,
          at_, on, fun held => absurd (held ▸ ran) (LinkEffect.arrive_ne_held Mem _ _ now b), fun x up why back => ?_⟩
        obtain ⟨s'', es', refused, after', at', on', plain'⟩ := ref x up why back
        refine ⟨s'', es', refused, ⟨⟨⟨after', (refused_keeps_receive_limit refused).trans ((arrive_keeps_receive_limit ran).trans lim)⟩,
          (tail.append (linkEvents_normal_of_no_setting plain)).append (linkEvents_normal_of_no_setting plain')⟩, ?_⟩,
          at', on'⟩
        simpa [List.append_assoc] using left.append (more := es ++ es') (no_offered_answer_refused a b why)
      · exact .inr ⟨done, owes, control, es,
          ⟨⟨⟨after, (arrive_keeps_receive_limit ran).trans lim⟩, tail.append (linkEvents_normal_of_no_setting plain)⟩,
            linkLeft_offered left ((disabledV6EthConfigRel_logsOwn cfg).kept after) control (after.not_finished waits)⟩,
          at_, on⟩

/-- Normal-tail `LinkBundlePack` for `b`, also carrying `LinkLeftOnly`. -/
noncomputable def PublicBase.leftNormalLinkPack {p : PublicProfile} (b : PublicBase p) (l₀ : List LinkConfigEv) :
    LinkBundlePack b.freshLink b.mtu LinkConfigEv where
  r₁ := b.link.r₁
  Rel₁ := LinkLeftNormalFrom b.link.r₁ b.link.Rel₁ l₀
  start₁ := ⟨⟨b.link.start₁, .nil_log⟩, leftOnlyAt_nil []⟩
  m₁ := by
    rw [b.linkRfc, b.linkRel]
    exact configuredLinkRelForMedium_leftNormal_meets_rfc b.linkCfg b.mtu b.linkMtu b.medium l₀
  resolving rq hrel := by
    obtain ⟨token, run, next⟩ := b.link.resolving rq hrel.1.1
    refine ⟨token, run, ⟨next, hrel.1.2⟩, ?_⟩
    simpa using hrel.2.append (more := []) (by intro x mem; cases token <;> simp at mem)
  handsV6 hlt := fun s h x ⟨l, hrel⟩ hmem => b.link.handsV6 hlt s h x ⟨l, hrel.1.1⟩ hmem

end Lift

#print axioms leftOnlyAt_nil
#print axioms LeftOnlyAt.append
#print axioms LeftOnlyAt.offered
#print axioms configuredLinkRelForMedium_leftNormal_meets_rfc
#print axioms PublicBase.leftNormalLinkPack

end StackGlue.Poll
