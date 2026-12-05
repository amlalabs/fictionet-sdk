import DhcpEngine.Effect.Server.Select.Pick
import DhcpEngine.Effect.Server.Select.DraftPush
import DhcpEngine.Effect.Server.Config.Octets

/-! # `select::push_pick`, the one place proofs read it

`push_pick draft ctx code pick`: nothing for `Nothing`; else
`Draft::push` of the octets the pick holds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerDraft DhcpServerPicks DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerParams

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
      server.select.push_pick d ctx code pk = server.select.Draft.push d code v →
      pickBytes ctx.config ctx.binding pk = some v.val →
      Nonempty (PushPickResult d ctx code pk) := by
    intro v hpush hv
    obtain ⟨d', hp, hd', ⟨hi, hn⟩⟩ := push_spec d code v hd
    exact ⟨{
      ok_flag := _
      draft' := d'
      result := hpush.trans hp
      draft_ok := hd'
      items_eq := fun hb => by
        have c := of_decide_eq_true hb
        rw [hi, ite_t _ _ c, hv]; rfl
      when_some := fun w hw h1 h2 => by
        rw [hv, Option.some.injEq] at hw
        subst hw
        exact ⟨decide_eq_true ⟨h1, h2⟩, (hn ⟨h1, h2⟩).1, (hn ⟨h1, h2⟩).2⟩
      when_none := fun hn' => by simp [hv] at hn'
    }⟩
  cases pk with
  | Nothing =>
    exact ⟨{
      ok_flag := true, draft' := d, result := rfl, draft_ok := hd
      items_eq := fun _ => by simp [pickBytes]
      when_some := fun v hv => by simp [pickBytes] at hv
      when_none := fun _ => ⟨rfl, rfl⟩
    }⟩
  | Configured sp =>
    obtain ⟨s, hs, hsv⟩ := DhcpServerEffect.octets_eq ctx.config.values sp hok
    exact generic s (by unfold server.select.push_pick; dsimp only; rw [hs, bind_ok])
      (by rw [hsv]; rfl)
  | Stored st ln =>
    have hok' : st.val + ln.val ≤ 308 := hok
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := st) (y := ln) (by
      have := DhcpEncode.usize_max_ge_2_32; omega))
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step ctx.binding.octets { start := st, «end» := i }
        (by change st.val ≤ i.val; omega) (by change i.val ≤ (308#usize).val; simp; omega))
    refine generic s (by unfold server.select.push_pick; dsimp only; rw [hi, bind_ok, hs, bind_ok]) ?_
    rw [hsv.1]
    simp only [pickBytes, List.slice, Option.some.injEq]
    congr 1
    rw [hiv]; simp
  | Default ln b =>
    have hok' : ln.val ≤ 4 := hok
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
        (by change ln.val ≤ b.to_slice.val.length; simp; omega))
    refine generic s (by
      unfold server.select.push_pick
      dsimp only
      simp only [Array.index_SliceIndexRangeToUsizeSlice]
      rw [hs, bind_ok]) ?_
    rw [hsv.1]
    simp [pickBytes, List.slice, Array.to_slice]

end DhcpServerParams
