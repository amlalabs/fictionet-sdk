import DhcpEngine.Effect.Server.Select.PushPick
import DhcpEngine.Effect.Server.Select.ConfigParam

/-! # `select::parameters`, the one place proofs read it

`parameters draft ctx` walks the codes 1 to 254 and pushes, in code order,
every configuration code but T1 and T2 (`config_param`) whose choice
(`choice`) holds a value (`push_pick`). `paramList` is that list;
`parameters_run`: on success the draft gains exactly `paramList`, and it
succeeds when the list fits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerDraft DhcpServerPicks DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerParams

/-- Code `n` as an octet. -/
def u8of (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

theorem u8of_val (n : Nat) : (u8of n).val = n % 256 := by
  simp [u8of, UScalar.val]

/-- The pick `choice` makes for a code. -/
def pickOf (ctx : server.select.Context) (code : U8) : server.select.Pick :=
  match (server.select.choice ctx code).match with
  | .ok pk => pk
  | _ => .Nothing

theorem pickOf_eq (ctx : server.select.Context) (code : U8) (pk : server.select.Pick)
    (h : server.select.choice ctx code = ok pk) : pickOf ctx code = pk := by
  simp [pickOf, h, Result.match.ok]

/-- The options `parameters` adds from code `lo` on. -/
def paramList (ctx : server.select.Context) (lo : Nat) : List (U8 × List U8) :=
  (List.range' lo (255 - lo)).filterMap (fun n =>
    if selected (u8of n) then
      (pickBytes ctx.config ctx.binding (pickOf ctx (u8of n))).map (fun v => (u8of n, v))
    else none)

theorem paramList_ge (ctx : server.select.Context) (lo : Nat) (h : lo < 255) :
    paramList ctx lo =
      (if selected (u8of lo) then
        ((pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo))).map (fun v => (u8of lo, v))).toList
       else []) ++ paramList ctx (lo + 1) := by
  unfold paramList
  have : 255 - lo = (255 - (lo + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.filterMap_cons]
  by_cases hs : selected (u8of lo) = true
  · cases hp : pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo)) <;> simp [hs]
  · simp [hs]

theorem paramList_end (ctx : server.select.Context) : paramList ctx 255 = [] := by
  simp [paramList]

theorem cast_u8of (code : U32) : UScalar.cast .U8 code = u8of code.val :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, u8of_val]; simp)

theorem paramList_cons_length (ctx : server.select.Context) (lo : Nat) (h : lo < 255) :
    (paramList ctx lo).length =
      (if selected (u8of lo) then
        ((pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo))).map (fun v => (u8of lo, v))).toList.length
       else 0) + (paramList ctx (lo + 1)).length := by
  rw [paramList_ge ctx lo h]; split <;> simp

/-- The loop of `parameters`, from code `code` on. -/
theorem params_loop_spec (ctx : server.select.Context)
    (hch : ∀ code, ∃ pk, server.select.choice ctx code = ok pk ∧ PickOk ctx.config pk) :
    ∀ n (code : U32) (d : server.select.Draft), 255 - code.val = n → code.val ≤ 255 → DraftOk d →
      ∃ b d', server.select.parameters_loop d ctx.config.pools ctx.config.values
          ctx.config.explicit ctx.config.clients ctx.config.classes ctx.config.subnets
          ctx.config.recognized ctx.config.host ctx.config.default_lease ctx.config.maximum_lease
          ctx.config.lease_requests ctx.config.offer_hold_ms ctx.config.decline_probation_s
          ctx.config.unicast ctx.config.boot_server ctx.config.server_name ctx.config.boot_file
          ctx.config.client_id_bytes_max ctx.config.vendor_items ctx.pool ctx.key ctx.request
          ctx.joined ctx.binding code = ok (b, d') ∧ DraftOk d' ∧
        (b = true → itemsOf d' = itemsOf d ++ paramList ctx code.val) ∧
        (d.count.val + (paramList ctx code.val).length ≤ 160 →
          d.used.val + usedOf (paramList ctx code.val) ≤ 548 → b = true) := by
  intro n
  induction n with
  | zero =>
    intro code d hn hle hd
    have h255 : code.val = 255 := by omega
    rw [server.select.parameters_loop]
    have hlt : ¬ (code < 255#u32) := by change ¬ (code.val < 255); omega
    simp only [hlt, ↓reduceIte]
    refine ⟨true, d, rfl, ⟨hd, fun _ => ?_, fun _ _ => rfl⟩⟩
    rw [h255, paramList_end]; simp
  | succ n ih =>
    intro code d hn hle hd
    have hlt' : code.val < 255 := by omega
    rw [server.select.parameters_loop]
    have hlt : code < 255#u32 := by change code.val < 255; exact hlt'
    simp only [hlt, ↓reduceIte, lift, bind_ok, cast_u8of]
    obtain ⟨cb, hcb, hcbv⟩ := config_param_sel (u8of code.val)
    rw [hcb, bind_ok, hcbv]
    obtain ⟨code1, hc1, hc1v⟩ := Library.ok_of_spec (U32.add_spec (x := code) (y := 1#u32)
      (by scalar_tac))
    have hc1' : code1.val = code.val + 1 := by rw [hc1v]; simp
    have hrest := ih code1
    rw [paramList_ge ctx code.val hlt']
    by_cases hs : selected (u8of code.val) = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨pk, hpk, hok⟩ := hch (u8of code.val)
      rw [hpk, bind_ok, pickOf_eq _ _ pk hpk]
      obtain ⟨rpp⟩ :=
        push_pick_spec d ctx (u8of code.val) pk hd hok
      rw [rpp.result, bind_ok₂]
      cases hb1 : rpp.ok_flag with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨false, rpp.draft', rfl, ⟨rpp.draft_ok, fun hb => absurd hb (by simp), fun hfc hfu => ?_⟩⟩
        exfalso
        cases hv : pickBytes ctx.config ctx.binding pk with
        | none => exact absurd (hb1 ▸ (rpp.when_none hv).1) (by simp)
        | some v =>
          simp only [hv, Option.map_some, Option.toList_some, List.cons_append,
            List.nil_append, List.length_cons, usedOf_cons] at hfc hfu
          exact absurd (hb1 ▸ (rpp.when_some v hv (by omega) (by omega)).1) (by simp)
      | true =>
        simp only [↓reduceIte]
        rw [hc1, bind_ok]
        obtain ⟨b, d', hl, ⟨hd', hi, hf⟩⟩ := hrest rpp.draft' (by omega) (by omega) rpp.draft_ok
        rw [hc1'] at hi hf
        refine ⟨b, d', hl, ⟨hd', fun hb => by rw [hi hb, rpp.items_eq hb1, List.append_assoc], fun hfc hfu => ?_⟩⟩
        cases hv : pickBytes ctx.config ctx.binding pk with
        | none =>
          have hd_eq := (rpp.when_none hv).2
          rw [hd_eq] at hf
          simp only [hv, Option.map_none, Option.toList_none, List.nil_append] at hfc hfu
          exact hf hfc hfu
        | some v =>
          simp only [hv, Option.map_some, Option.toList_some, List.cons_append,
            List.nil_append, List.length_cons, usedOf_cons] at hfc hfu
          obtain ⟨-, hc', hu'⟩ := rpp.when_some v hv (by omega) (by omega)
          exact hf (by omega) (by omega)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [hc1, bind_ok]
      obtain ⟨b, d', hl, ⟨hd', hi, hf⟩⟩ := hrest d (by omega) (by omega) hd
      rw [hc1'] at hi hf
      exact ⟨b, d', hl, ⟨hd', hi, hf⟩⟩

/-- The effect lemma of `select::parameters`, through `choice`'s answers. -/
theorem parameters_run (ctx : server.select.Context)
    (hch : ∀ code, ∃ pk, server.select.choice ctx code = ok pk ∧ PickOk ctx.config pk)
    (d : server.select.Draft) (hd : DraftOk d) :
    ∃ b d', server.select.parameters d ctx = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf d ++ paramList ctx 1) ∧
      (d.count.val + (paramList ctx 1).length ≤ 160 →
        d.used.val + usedOf (paramList ctx 1) ≤ 548 → b = true) := by
  unfold server.select.parameters
  exact params_loop_spec ctx hch _ 1#u32 d rfl (by simp) hd

end DhcpServerParams
