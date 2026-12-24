import LinkLayer.Effect.ArriveOutcomes
import LinkLayer.Top.AtLimit
import LinkLayer.Top.Form.EventSetting

/-! # The link's calls log events of its own form

`LogsOwn c₀ rd Rel` is what the proofs of the three kinds of link say of each call from a state `Rel`: the
clauses of `MeetsRfc`, and that the call logs no setting, or, for a call of the API, only its own.

The rules are met from it on `Rel` (`LogsOwn.meets`), and on `Rel` of a link whose log has had only events of
the link's own form since `l₀` (`LogsOwn.meets_since`). -/

open Aeneas Aeneas.Std Result
open LinkLayerState
open Machines Machines.Calls

open LinkReceiveLimit (AtLimit Unlimited meets_at_limit meets_unlimited)

set_option autoImplicit false

namespace LinkLayerForm

/-- What crossed is read into the rules' inputs and outputs. -/
local notation "LinkReading" => Reading _root_.Link.Calls.Below _root_.Link.Calls.Up _root_.Link.Calls.Above
  _root_.Link.Calls.Down (Took (fictionet_interface_frames.Wire (Slice U8)) fictionet_interface_datagrams.SendRefusal)
  (Told (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal)
  (Asked (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
  (Item fictionet_interface_frames.Device fictionet_interface_frames.Device)

/-- The clauses of `MeetsRfc` for `Rel`, each with what the call logs. -/
structure LogsOwn (c₀ : _root_.Link.Calls.Config) (rd : LinkReading)
    (Rel : ArrayLink → List LinkConfigEv → LinkCrossed → Prop) : Prop where
  kept : ∀ {s l h}, Rel s l h → Kept (linkConfigRfc c₀) rd l h
  arrive : ∀ {s l h} (now : U64) (b : fictionet_interface_frames.Wire (Slice U8)), Rel s l h →
    b.bytes.length ≤ s.receive_limit.val →
    ∃ a s', linkTakes.arrive s now b = ok (a, s') ∧ Hands (fun _ _ => True) b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          OnTime (linkConfigRfc c₀) (l ++ es) es' ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
        ∀ e ∈ es, ¬ e.IsSetting) ∨
       (a = .Done ∧ (OwesPrepare linkTakes s now ∨ HeldBack linkTakes s now) ∧
        (linkConfigRfc c₀).controlOnly l (rd.below (downs h) (.record b)) ∧
        ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting))
  call : ∀ {s l h} (now : U64) (q : fictionet_interface_packets.LinkCall), Rel s l h →
    ∃ x s' es, linkApi.call s now q = ok (x, s') ∧
      Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) ∧
      ∀ e ∈ es, e.IsSetting → e.IsCall q
  pull : ∀ {s l h} (now : U64), Rel s l h →
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        OnTime (linkConfigRfc c₀) (l ++ es) es' ((linkConfigRfc c₀).clock (l ++ es) now)
          ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
      ∀ e ∈ es, ¬ e.IsSetting
  header : ∀ {s l h} (rq : fictionet_interface_packets.Frame U32), Rel s l h → ∃ o prepared,
    linkLayer.header s rq = ok (o, prepared) ∧ Rel prepared l h ∧ linkLayer.header prepared rq = ok (o, prepared) ∧
    (∀ hd, o = .Now hd →
      hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
      (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.bytes.val →
        ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          (pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
          Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          ∀ e ∈ es, ¬ e.IsSetting) ∧
      ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
        headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64, ∃ es,
          Rel prepared (l ++ es)
            (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          ∀ e ∈ es, ¬ e.IsSetting) ∧
    (o = .Later → ∀ (now : U64) s', linkLayer.want prepared now rq = ok s' →
      ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, linkLayer.header s' rq = ok (.Later, waiting)) →
      Busy linkTakes s' now ∧ ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
        ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ now : U64, ∃ es,
      Rel prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting)
  want : ∀ {s l h} (now : U64) (rq : fictionet_interface_packets.Frame U32), Rel s l h →
    ∃ s' es, linkLayer.want s now rq = ok s' ∧ Rel s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting
  prepare : ∀ {s l h} (now : U64), Rel s l h →
    ∃ o s' es, linkLayer.prepare s now = ok (o, s') ∧ Rel s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      (∀ hd, o = some hd →
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧ hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            OnTime (linkConfigRfc c₀) (l ++ es) es' ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            OnTime (linkConfigRfc c₀) (l ++ es) es' ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
          DeferredThen (linkConfigRfc c₀) rd Rel s'' (l ++ es) es' h hd.requested now ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          OnTime (linkConfigRfc c₀) (l ++ es) es' ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting)) ∧
      (o = none →
        OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now) ∧
        ((∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, linkLayer.wake s' = ok w → (linkConfigRfc c₀).clock l now < w.val →
            ¬ (linkConfigRfc c₀).Due (l ++ es) ((linkConfigRfc c₀).clock l now)) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (linkConfigRfc c₀).Recoverable (l ++ es) ((linkConfigRfc c₀).latest (l ++ es)) →
            (linkConfigRfc c₀).Finished (l ++ es))) ∧
      ∀ e ∈ es, ¬ e.IsSetting
  unblocked : ∀ {s l h}, Rel s l h → ∃ s', linkLayer.unblocked s = ok s' ∧ Rel s' l h
  wake : ∀ {s l h}, Rel s l h → ∃ w : U64, linkLayer.wake s = ok w ∧
    ((linkConfigRfc c₀).Recoverable l ((linkConfigRfc c₀).latest l) →
      ∀ t, ¬ (linkConfigRfc c₀).Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress : ∃ (rank burst : ArrayLink → Nat),
    (∀ {s l h} (now : U64) s', Rel s l h → linkTakes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → linkTakes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → linkLayer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
    (∀ {s l h} (now : U64) s' s'' (w : U64), Rel s l h → linkLayer.prepare s now = ok (none, s') →
      linkTakes.pull s' now = ok (.Nothing, s'') → linkLayer.wake s' = ok w → w.val ≠ U64.max →
      (linkConfigRfc c₀).clock l now < U64.max / 2 →
      (linkConfigRfc c₀).clock l now < w.val ∧
        ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
          (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
            (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧ linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
            rank s3 < rank s')) ∧
    (∀ {s l h} (now : U64) hd s' out s'' out', Rel s l h → linkLayer.prepare s now = ok (some hd, s') →
      out.length = hd.len.val → linkLayer.emit s' now out = ok (s'', out') → burst s'' < burst s) ∧
    (∀ {s l h} (now : U64) hd s' f s'', Rel s l h → linkLayer.prepare s now = ok (some hd, s') →
      linkLayer.unsent s' now f = ok s'' → burst s'' < burst s)

variable {c₀ : _root_.Link.Calls.Config} {rd : LinkReading} {Rel : ArrayLink → List LinkConfigEv → LinkCrossed → Prop}

/-- The rules met on `Rel` and a fact `P` of the log that events of the link's own form keep. -/
theorem LogsOwn.meets_with (logs : LogsOwn c₀ rd Rel) {P : List LinkConfigEv → Prop}
    (grow : ∀ {l es}, P l → (∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) → P (l ++ es)) (limit : Usize) :
    MeetsRfc linkTakes linkApi (linkConfigRfc c₀) rd (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit fun s l h => Rel s l h ∧ P l)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  have own {l es} (is : P l) (plain : ∀ e ∈ es, ¬ e.IsSetting) : P (l ++ es) :=
    grow is (linkEvents_normal_of_no_setting plain)
  refine meets_at_limit
    { kept := fun rel => logs.kept rel.1
      arrive := fun _ _ _ none_ => none_.elim
      call := fun now q _ ⟨rel, is⟩ => ?call
      pull := fun now ⟨rel, is⟩ => ?pull
      header := fun rq ⟨rel, is⟩ => ?header
      want := fun now rq ⟨rel, is⟩ => ?want
      prepare := fun now ⟨rel, is⟩ => ?prepare
      unblocked := fun ⟨rel, is⟩ =>
        let ⟨s', ran, after⟩ := logs.unblocked rel
        ⟨s', ran, after, is⟩
      wake := fun rel => logs.wake rel.1
      progress := ?progress } (fun now b ⟨rel, is⟩ fits => ?arrive) limit
  case call =>
    obtain ⟨x, s', es, ran, after, at_, on, normal, -⟩ := logs.call now q rel
    exact ⟨x, s', es, ran, ⟨after, grow is normal⟩, at_, on⟩
  case pull =>
    obtain ⟨p, s', es, ran, after, at_, on, refusal, plain⟩ := logs.pull now rel
    refine ⟨p, s', es, ran, ⟨after, own is plain⟩, at_, on, fun x up why back => ?_⟩
    obtain ⟨s'', es', refused, after', at', on', plain'⟩ := refusal x up why back
    exact ⟨s'', es', refused, ⟨after', own (own is plain) plain'⟩, at', on'⟩
  case header =>
    obtain ⟨o, prepared, ran, after, again, answered, later, never⟩ := logs.header rq rel
    refine ⟨o, prepared, ran, ⟨after, is⟩, again, fun hd given => ?_, later, fun f given now => ?_⟩
    · obtain ⟨len, least, wrap, refusal⟩ := answered hd given
      refine ⟨len, least, fun now out fits sized => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, wrapped, same, kept, padded, after, at_, on, plain⟩ := wrap now out fits sized
        exact ⟨s', out', es, wrapped, same, kept, padded, ⟨after, own is plain⟩, at_, on⟩
      · obtain ⟨g, refused, each⟩ := refusal f selected
        refine ⟨g, refused, fun now => ?_⟩
        obtain ⟨es, after, at_, on, plain⟩ := each now
        exact ⟨es, ⟨after, own is plain⟩, at_, on⟩
    · obtain ⟨es, after, at_, on, plain⟩ := never f given now
      exact ⟨es, ⟨after, own is plain⟩, at_, on⟩
  case want =>
    obtain ⟨s', es, ran, after, at_, on, plain⟩ := logs.want now rq rel
    exact ⟨s', es, ran, ⟨after, own is plain⟩, at_, on⟩
  case prepare =>
    obtain ⟨o, s', es, ran, after, at_, answered, quiet, plain⟩ := logs.prepare now rel
    refine ⟨o, s', es, ran, ⟨after, own is plain⟩, at_, fun hd given => ?_, quiet⟩
    obtain ⟨len, sized, on, emit, unsent, deferred⟩ := answered hd given
    refine ⟨len, sized, on, fun out room => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', emitted, length, after, at_, on, plain'⟩ := emit out room
      exact ⟨s'', out', es', emitted, length, ⟨after, own (own is plain) plain'⟩, at_, on⟩
    · obtain ⟨s'', es', dropped, after, at_, on, plain'⟩ := unsent f
      exact ⟨s'', es', dropped, ⟨after, own (own is plain) plain'⟩, at_, on⟩
    · obtain ⟨s'', es', marked, ⟨after, deferral⟩, at_, on, plain'⟩ := deferred
      exact ⟨s'', es', marked, ⟨⟨after, own (own is plain) plain'⟩, deferral⟩, at_, on⟩
  case progress =>
    obtain ⟨rank, burst, taken, nothing, none_, wakes, emits, unsents⟩ := logs.progress
    exact ⟨rank, burst, fun now s' rel => taken now s' rel.1, fun now s' rel => nothing now s' rel.1,
      fun now s' rel => none_ now s' rel.1, fun now s' s'' w rel => wakes now s' s'' w rel.1,
      fun now hd s' out s'' out' rel => emits now hd s' out s'' out' rel.1,
      fun now hd s' f s'' rel => unsents now hd s' f s'' rel.1⟩
  case arrive =>
    obtain ⟨a, s', ran, hands, ⟨es, after, at_, on, refusal, plain⟩ | ⟨done, owes, left, es, after, at_, on, plain⟩⟩ :=
      logs.arrive now b rel fits
    · refine ⟨a, s', ran, hands, .inl ⟨es, fun open_ => ⟨after open_, own is plain⟩, at_, on, fun held => ?_,
        fun x up why back => ?_⟩⟩
      · exact absurd (held ▸ ran) (LinkEffect.arrive_ne_held Mem _ _ now b)
      · obtain ⟨s'', es', refused, after', at', on', plain'⟩ := refusal x up why back
        exact ⟨s'', es', refused, ⟨after', own (own is plain) plain'⟩, at', on'⟩
    · exact ⟨a, s', ran, hands, .inr ⟨done, owes, left, es, ⟨after, own is plain⟩, at_, on⟩⟩

/-- The rules met on `Rel`, whatever the receive limit. -/
theorem LogsOwn.meets (logs : LogsOwn c₀ rd Rel) (limit : Usize) :
    MeetsRfc linkTakes linkApi (linkConfigRfc c₀) rd (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit Rel)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  simpa only [and_true] using logs.meets_with (P := fun _ => True) (fun _ _ => trivial) limit

/-- Only events of the link's own form are logged after `l₀`: a log that starts with `l₀` goes on so. -/
private theorem since_append {l₀ l es : List LinkConfigEv}
    (since : l₀ <+: l → ∀ e ∈ l.drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev)
    (normal : ∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) :
    l₀ <+: l ++ es → ∀ e ∈ (l ++ es).drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev := by
  intro starts e member
  rw [List.drop_append] at member
  rcases List.mem_append.mp member with old | new
  · refine since (List.prefix_of_prefix_length_le starts (List.prefix_append l es) ?_) e old
    by_contra short
    rw [List.drop_eq_nil_of_le (by omega)] at old
    cases old
  · exact normal e (List.mem_of_mem_drop new)

/-- The rules met by a link that takes a frame of any length, whose log has had only events of the link's own
form since `l₀`. `mtu` is asked of related states alone: without one there is nothing to show. -/
theorem LogsOwn.meets_since (logs : LogsOwn c₀ rd Rel) (deviceMtu : U32)
    (mtu : ∀ {s l h}, Rel s l h → c₀.station.deviceMtu = deviceMtu.val) (l₀ : List LinkConfigEv) :
    MeetsRfc linkTakes linkApi (linkConfigRfc c₀) rd (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True)
      (fun s l h => Unlimited Rel s l h ∧
        (l₀ <+: l → ∀ e ∈ l.drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  by_cases related : ∃ s l h, Rel s l h
  · obtain ⟨s, l, h, rel⟩ := related
    have bound : _root_.Link.Calls.linkMaxFrameFor deviceMtu = max 60 (14 + c₀.station.deviceMtu) := by
      rw [mtu rel]; rfl
    have down : _root_.Link.Calls.linkSizedDownFor deviceMtu = fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu) := by
      funext _ n; rw [mtu rel]; rfl
    rw [bound, down]
    have met := meets_unlimited (logs.meets_with (P := fun l => l₀ <+: l → ∀ e ∈ l.drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev)
      since_append)
    refine cast ?_ met
    congr 1
    funext s l h
    exact propext and_right_comm
  · have none_ {s l h} (rel : Rel s l h) : False := related ⟨s, l, h, rel⟩
    exact
      { kept := fun rel => (none_ rel.1.1).elim
        arrive := fun _ _ rel => (none_ rel.1.1).elim
        call := fun _ _ _ rel => (none_ rel.1.1).elim
        pull := fun _ rel => (none_ rel.1.1).elim
        header := fun _ rel => (none_ rel.1.1).elim
        want := fun _ _ rel => (none_ rel.1.1).elim
        prepare := fun _ rel => (none_ rel.1.1).elim
        unblocked := fun rel => (none_ rel.1.1).elim
        wake := fun rel => (none_ rel.1.1).elim
        progress := ⟨fun _ => 0, fun _ => 0, fun _ _ rel => (none_ rel.1.1).elim, fun _ _ rel => (none_ rel.1.1).elim,
          fun _ _ rel => (none_ rel.1.1).elim, fun _ _ _ _ rel => (none_ rel.1.1).elim,
          fun _ _ _ _ _ _ rel => (none_ rel.1.1).elim, fun _ _ _ _ _ rel => (none_ rel.1.1).elim⟩ }

#print axioms LogsOwn.meets
#print axioms LogsOwn.meets_since

end LinkLayerForm
