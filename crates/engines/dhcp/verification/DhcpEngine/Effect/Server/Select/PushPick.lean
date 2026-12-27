import DhcpEngine.Lemmas.Server.Select.Pick
import DhcpEngine.Effect.Server.Select.DraftPush
import DhcpEngine.Effect.Server.Config.Octets

/-! # `select::push_pick`, the one place proofs read it

`push_pick draft ctx code pick`: nothing for `Nothing`; else
`Draft::push` of the octets the pick holds.

Form: branching (four outcomes, one per kind of pick). `PushPickRun` has one
constructor per outcome and `push_pick_effect` is the iff;
`push_pick_spec` builds a run and reads what the push did to the draft. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerDraft DhcpServerPicks DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerParams

/-- A run of `push_pick`, one constructor per outcome. -/
inductive PushPickRun (d : server.select.Draft) (ctx : server.select.Context) (code : U8) :
    server.select.Pick → Bool × server.select.Draft → Prop
  /-- Nothing to push: the draft stays. -/
  | nothing : PushPickRun d ctx code .Nothing (true, d)
  /-- A configured value: the push of its octets (`config::octets`). -/
  | configured {sp : server.config.Span} {s : Slice U8} {r : Bool × server.select.Draft}
      (octets : server.config.octets ctx.config.values sp = ok s)
      (push : server.select.Draft.push d code s = ok r) :
      PushPickRun d ctx code (.Configured sp) r
  /-- A stored value: the push of its octets in the binding. -/
  | stored {st ln i : Usize} {s : Slice U8} {r : Bool × server.select.Draft}
      (stop : st + ln = ok i)
      (octets : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) ctx.binding.octets
        { start := st, «end» := i } = ok s)
      (push : server.select.Draft.push d code s = ok r) :
      PushPickRun d ctx code (.Stored st ln) r
  /-- A default: the push of its octets. -/
  | default_ {ln : Usize} {b : Array U8 4#usize} {s : Slice U8} {r : Bool × server.select.Draft}
      (octets : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b { «end» := ln } = ok s)
      (push : server.select.Draft.push d code s = ok r) :
      PushPickRun d ctx code (.Default ln b) r

/-- The effect lemma of `select::push_pick`. -/
theorem push_pick_effect (d : server.select.Draft) (ctx : server.select.Context) (code : U8)
    (pk : server.select.Pick) (r : Bool × server.select.Draft) :
    server.select.push_pick d ctx code pk = ok r ↔ PushPickRun d ctx code pk r := by
  unfold server.select.push_pick
  constructor
  · intro h
    cases pk with
    | Nothing => cases DhcpServerEffect.ok_inj h; exact .nothing
    | Configured sp =>
      obtain ⟨s, hs, h⟩ := DhcpServerEffect.bind_ok_iff.1 h
      exact .configured hs h
    | Stored st ln =>
      obtain ⟨i, hi, h⟩ := DhcpServerEffect.bind_ok_iff.1 h
      obtain ⟨s, hs, h⟩ := DhcpServerEffect.bind_ok_iff.1 h
      exact .stored hi hs h
    | Default ln b =>
      obtain ⟨s, hs, h⟩ := DhcpServerEffect.bind_ok_iff.1 h
      exact .default_ hs h
  · intro hr
    cases hr with
    | nothing => rfl
    | configured hs hp => simp only [hs, bind_ok, hp]
    | stored hi hs hp => simp only [hi, bind_ok, hs, hp]
    | default_ hs hp => simp only [hs, bind_ok, hp]

/-- Result of `select::push_pick`: updates the draft if the pick carries bytes
and room permits, preserving `DraftOk`. -/
structure PushPickResult (d : server.select.Draft) (ctx : server.select.Context)
    (code : U8) (pk : server.select.Pick) where
  ok_flag : Bool
  draft' : server.select.Draft
  result : server.select.push_pick d ctx code pk = ok (ok_flag, draft')
  draft_ok : DraftOk draft'
  items_eq : ok_flag = true → itemsOf draft' = itemsOf d ++
    ((pickBytes ctx.config ctx.binding pk).map (fun v => (code, v))).toList
  when_some : ∀ v, pickBytes ctx.config ctx.binding pk = some v →
    d.count.val < 160 → v.length + d.used.val ≤ 548 → ok_flag = true ∧
      draft'.count.val = d.count.val + 1 ∧ draft'.used.val = d.used.val + v.length
  when_none : pickBytes ctx.config ctx.binding pk = none → ok_flag = true ∧ draft' = d

theorem push_pick_spec (d : server.select.Draft) (ctx : server.select.Context) (code : U8)
    (pk : server.select.Pick) (hd : DraftOk d) (hok : PickOk ctx.config pk) :
    Nonempty (PushPickResult d ctx code pk) := by
  have generic : ∀ (v : Slice U8),
      (∀ r, server.select.Draft.push d code v = ok r → PushPickRun d ctx code pk r) →
      pickBytes ctx.config ctx.binding pk = some v.val →
      Nonempty (PushPickResult d ctx code pk) := by
    intro v hpush hv
    obtain ⟨d', hp, hd', ⟨hi, hn⟩⟩ := push_spec d code v hd
    exact ⟨{
      ok_flag := _
      draft' := d'
      result := (push_pick_effect d ctx code pk _).mpr (hpush _ hp)
      draft_ok := hd'
      items_eq := fun hb => by
        have c := of_decide_eq_true hb
        rw [hi, ite_eq_left c, hv]; rfl
      when_some := fun w hw h1 h2 => by
        rw [hv, Option.some.injEq] at hw
        subst hw
        exact ⟨decide_eq_true ⟨h1, h2⟩, (hn ⟨h1, h2⟩).1, (hn ⟨h1, h2⟩).2⟩
      when_none := fun hn' => by simp [hv] at hn'
    }⟩
  cases pk with
  | Nothing =>
    exact ⟨{
      ok_flag := true, draft' := d, result := (push_pick_effect d ctx code _ _).mpr .nothing
      draft_ok := hd
      items_eq := fun _ => by simp [pickBytes]
      when_some := fun v hv => by simp [pickBytes] at hv
      when_none := fun _ => ⟨rfl, rfl⟩
    }⟩
  | Configured sp =>
    obtain ⟨s, hs, hsv⟩ := DhcpServerEffect.octets_eq ctx.config.values sp hok
    exact generic s (fun _ hp => .configured hs hp)
      (by rw [hsv]; rfl)
  | Stored st ln =>
    have hok' : st.val + ln.val ≤ 308 := hok
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := st) (y := ln) (by
      have := DhcpEncode.usize_max_ge_2_32; omega))
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step ctx.binding.octets { start := st, «end» := i }
        (by change st.val ≤ i.val; omega) (by change i.val ≤ (308#usize).val; simp; omega))
    refine generic s (fun _ hp => .stored hi hs hp) ?_
    rw [hsv.1]
    simp only [pickBytes, List.slice, Option.some.injEq]
    congr 1
    rw [hiv]; simp
  | Default ln b =>
    have hok' : ln.val ≤ 4 := hok
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
        (by change ln.val ≤ b.to_slice.val.length; simp; omega))
    refine generic s (fun _ hp => .default_ (by
      simp only [Array.index_SliceIndexRangeToUsizeSlice]; exact hs) hp) ?_
    rw [hsv.1]
    simp [pickBytes, List.slice, Array.to_slice]

end DhcpServerParams
