import LinkLayer.Top.AtLimit
import LinkLayer.Top.Form.EventSetting

/-! # What the link says of a packet it is asked to send

`AnswersHeader c₀ Rel s l h rq` is the clause `header` of `MeetsRfc` for `Rel`, with two things more. The calls log
no setting. And they leave nothing late at a later time that was not late before them: a refusal at any time from
the clock on, a sent packet at the clock and the time after. A sent packet may start the delay of a stale neighbor,
which is probed seconds later, so for it no later time would be true. -/

open Aeneas Aeneas.Std Result
open LinkLayerState
open Machines Machines.Calls
open LinkReceiveLimit (AtLimit wrap_keeps header_keeps)

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {Rel : lm.State → List LinkConfigEv → LinkCrossed → Prop}
  {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {rq : fictionet_interface_packets.Frame U32}

def AnswersHeader (c₀ : _root_.Link.Calls.Config) (Rel : lm.State → List LinkConfigEv → LinkCrossed → Prop)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed) (rq : fictionet_interface_packets.Frame U32) : Prop :=
  ∃ o prepared,
  lm.layer.header s rq = ok (o, prepared) ∧ Rel prepared l h ∧ lm.layer.header prepared rq = ok (o, prepared) ∧
  (∀ hd, o = .Now hd →
    hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
    (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.bytes.val →
      ∃ s' out' es, lm.layer.wrap prepared now rq out = ok (s', out') ∧ out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        (pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
          .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        (∀ t, (linkConfigRfc c₀).clock l now ≤ t → t ≤ (linkConfigRfc c₀).clock l now + 1 →
          OnTime (linkConfigRfc c₀) l es t t) ∧
        ∀ e ∈ es, ¬ e.IsSetting) ∧
    ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
      headerRefusal lm.layer prepared hd.len selected f = ok g ∧ ∀ now : U64, ∃ es,
        Rel prepared (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        (∀ t, (linkConfigRfc c₀).clock l now ≤ t → OnTime (linkConfigRfc c₀) l es t t) ∧
        ∀ e ∈ es, ¬ e.IsSetting) ∧
  (o = .Later → ∀ (now : U64) s', lm.layer.want prepared now rq = ok s' →
    ((∃ s₀, lm.layer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, lm.layer.header s' rq = ok (.Later, waiting)) →
    Busy lm.takes s' now ∧ ∀ s'', lm.layer.prepare s' now = ok (none, s'') →
      ∃ w, lm.layer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
  (∀ f, o = .Never f → ∀ now : U64, ∃ es,
    Rel prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
    (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
    (∀ t, (linkConfigRfc c₀).clock l now ≤ t → OnTime (linkConfigRfc c₀) l es t t) ∧
    ∀ e ∈ es, ¬ e.IsSetting)

/-- The calls keep the receive limit. -/
theorem AnswersHeader.at_limit (answers : AnswersHeader c₀ Rel s l h rq) {limit : Usize}
    (at_ : s.receive_limit = limit) : AnswersHeader c₀ (AtLimit limit Rel) s l h rq := by
  obtain ⟨o, prepared, ran, after, again, answered, later, never⟩ := answers
  have at' : prepared.receive_limit = limit := (header_keeps ran).trans at_
  refine ⟨o, prepared, ran, ⟨after, at'⟩, again, fun hd given => ?_, later, fun f given now => ?_⟩
  · obtain ⟨len, least, wrap, refusal⟩ := answered hd given
    refine ⟨len, least, fun now out fits sized => ?_, fun f selected => ?_⟩
    · obtain ⟨s', out', es, wrapped, same, kept, padded, after, rest⟩ := wrap now out fits sized
      exact ⟨s', out', es, wrapped, same, kept, padded, ⟨after, (wrap_keeps wrapped).trans at'⟩, rest⟩
    · obtain ⟨g, refused, each⟩ := refusal f selected
      refine ⟨g, refused, fun now => ?_⟩
      obtain ⟨es, after, rest⟩ := each now
      exact ⟨es, ⟨after, at'⟩, rest⟩
  · obtain ⟨es, after, rest⟩ := never f given now
    exact ⟨es, ⟨after, at'⟩, rest⟩

#print axioms AnswersHeader.at_limit

end LinkLayerForm
