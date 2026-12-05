import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Effect.Server.Select.Parameters

/-! # The parameters of a reply (`select::parameters`)

`parameters` walks the codes 1 to 254 and pushes, in code order, every
configuration code but T1 and T2 whose choice is a value. `paramList` is
that list; `parameters_spec`: on success the draft gains exactly
`paramList`, and it succeeds when the list fits. `paramList_opts`: the
list holds, for each such code, the value the spec's rules choose, and no
other code. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerEncode

namespace DhcpServerParams

/-! ## Pushing a pick -/

/-- `parameters`: the draft gains `paramList` from code 1. -/
theorem parameters_spec {ctx m net binding} (h : CtxSel ctx m net binding)
    (d : server.select.Draft) (hd : DraftOk d) :
    ∃ b d', server.select.parameters d ctx = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf d ++ paramList ctx 1) ∧
      (d.count.val + (paramList ctx 1).length ≤ 160 →
        d.used.val + usedOf (paramList ctx 1) ≤ 548 → b = true) :=
  parameters_run ctx (fun code => by
    obtain ⟨pk, hpk, hok, -⟩ := choice_spec h code
    exact ⟨pk, hpk, hok⟩) d hd

theorem u8of_self (code : U8) : u8of code.val = code :=
  UScalar.eq_of_val_eq (by rw [u8of_val]; have := code.hBounds; simp at this; omega)

/-- What each option of `paramList` is. -/
theorem paramList_mem (ctx : server.select.Context) :
    ∀ n lo, 255 - lo = n → ∀ x ∈ paramList ctx lo,
      lo ≤ x.1.val ∧ x.1.val < 255 ∧ selected x.1 = true ∧
        pickBytes ctx.config ctx.binding (pickOf ctx x.1) = some x.2 := by
  intro n
  induction n with
  | zero =>
    intro lo hn x hx
    rw [show paramList ctx lo = [] by simp [paramList]; omega] at hx
    cases hx
  | succ n ih =>
    intro lo hn x hx
    have hlo : lo < 255 := by omega
    rw [paramList_ge ctx lo hlo, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · rename_i hs
        cases hp : pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo)) with
        | none => rw [hp] at hx; cases hx
        | some v =>
          rw [hp] at hx
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
          subst hx
          refine ⟨?_, ?_, hs, hp⟩ <;> rw [u8of_val] <;> omega
      · cases hx
    · obtain ⟨h1, h2, h3, h4⟩ := ih (lo + 1) (by omega) x hx
      exact ⟨by omega, h2, h3, h4⟩

theorem paramList_nodup (ctx : server.select.Context) :
    ∀ n lo, 255 - lo = n → ((paramList ctx lo).map Prod.fst).Nodup := by
  intro n
  induction n with
  | zero =>
    intro lo hn
    rw [show paramList ctx lo = [] by simp [paramList]; omega]
    simp
  | succ n ih =>
    intro lo hn
    have hlo : lo < 255 := by omega
    rw [paramList_ge ctx lo hlo, List.map_append, List.nodup_append]
    refine ⟨?_, ih (lo + 1) (by omega), ?_⟩
    · split
      · cases pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo)) <;> simp
      · simp
    · intro a ha b hb hab
      subst hab
      have hb' := List.mem_map.mp hb
      obtain ⟨y, hy, hya⟩ := hb'
      have := (paramList_mem ctx _ (lo + 1) rfl y hy).1
      split at ha
      · cases hp : pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo)) with
        | none => rw [hp] at ha; simp at ha
        | some v =>
          rw [hp] at ha
          simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
            List.mem_singleton] at ha
          rw [hya, ha, u8of_val] at this
          omega
      · simp at ha

/-- The value `paramList` holds for a code. -/
theorem paramList_opts (ctx : server.select.Context) (code : U8) (hc : 1 ≤ code.val)
    (hc2 : code.val < 255) :
    optsOf (paramList ctx 1) (oct code) =
      if selected code then (pickBytes ctx.config ctx.binding (pickOf ctx code)).map octs
      else none := by
  have hnd := paramList_nodup ctx _ 1 rfl
  by_cases hs : selected code = true
  · rw [ite_eq_left hs]
    cases hp : pickBytes ctx.config ctx.binding (pickOf ctx code) with
    | none =>
      apply optsOf_none
      intro x hx hxc
      obtain ⟨_, _, _, hmp⟩ := paramList_mem ctx _ 1 rfl x hx
      rw [oct_inj hxc, hp] at hmp
      cases hmp
    | some v =>
      simp only [Option.map_some]
      apply optsOf_unique _ code v _ hnd
      -- the option of `code` is in the list
      have key : ∀ n lo, 255 - lo = n → lo ≤ code.val → (code, v) ∈ paramList ctx lo := by
        intro n
        induction n with
        | zero => intro lo hn hlo; omega
        | succ n ih =>
          intro lo hn hlo
          have hlo' : lo < 255 := by omega
          rw [paramList_ge ctx lo hlo', List.mem_append]
          by_cases he : lo = code.val
          · left
            subst he
            rw [u8of_self, ite_eq_left hs, hp]
            simp
          · right; exact ih (lo + 1) (by omega) (by omega)
      exact key _ 1 rfl hc
  · rw [ite_eq_right hs]
    apply optsOf_none
    intro x hx hxc
    have hm := paramList_mem ctx _ 1 rfl x hx
    rw [oct_inj hxc] at hm
    exact hs hm.2.2.1

end DhcpServerParams
