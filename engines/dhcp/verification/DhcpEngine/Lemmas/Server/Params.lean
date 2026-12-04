import DhcpEngine.Lemmas.Server.Choice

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

/-- Code `n` as an octet. -/
def u8of (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

theorem u8of_val (n : Nat) : (u8of n).val = n % 256 := by
  simp [u8of, UScalar.val]

/-- The codes `parameters` carries: configuration codes but T1 and T2. -/
def selected (code : U8) : Bool :=
  Dhcp.isConfigParam (oct code) && code != 58#u8 && code != 59#u8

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

theorem config_param_sel (code : U8) :
    ∃ b, server.select.config_param code = ok b ∧
      (b && code != 58#u8 && code != 59#u8) = selected code := by
  unfold server.select.config_param
  rw [DhcpEngineValues.configuration_code_spec, bind_ok]
  have h58 : ((⟨code.bv⟩ : UInt8) != 58) = (code != 58#u8) := by
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
    exact not_congr ⟨fun h => oct_inj h, fun h => h ▸ rfl⟩
  have h59 : ((⟨code.bv⟩ : UInt8) != 59) = (code != 59#u8) := by
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
    exact not_congr ⟨fun h => oct_inj h, fun h => h ▸ rfl⟩
  rw [h58, h59]
  split
  · rename_i hc
    refine ⟨true, rfl, ?_⟩
    simp only [selected]
    change (Dhcp.isConfigParam (oct code) && code != 58#u8 && code != 59#u8) = true at hc
    revert hc
    generalize Dhcp.isConfigParam (oct code) = A
    generalize (code != 58#u8) = B
    generalize (code != 59#u8) = C
    cases A <;> cases B <;> cases C <;> simp
  · rename_i hc
    refine ⟨_, rfl, ?_⟩
    simp only [selected]
    change ¬ (Dhcp.isConfigParam (oct code) && code != 58#u8 && code != 59#u8) = true at hc
    have e1 : decide (code = 58#u8) = !(code != 58#u8) := by by_cases h : code = 58#u8 <;> simp [h]
    have e2 : decide (code = 59#u8) = !(code != 59#u8) := by by_cases h : code = 59#u8 <;> simp [h]
    rw [e1, e2]
    revert hc
    generalize Dhcp.isConfigParam (oct code) = A
    generalize (code != 58#u8) = B
    generalize (code != 59#u8) = C
    cases A <;> cases B <;> cases C <;> simp

/-! ## Pushing a pick -/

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
    obtain ⟨s, hs, hsv⟩ := octets_spec ctx.config.values sp hok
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

theorem cast_u8of (code : U32) : UScalar.cast .U8 code = u8of code.val :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, u8of_val]; simp)

theorem paramList_cons_length (ctx : server.select.Context) (lo : Nat) (h : lo < 255) :
    (paramList ctx lo).length =
      (if selected (u8of lo) then
        ((pickBytes ctx.config ctx.binding (pickOf ctx (u8of lo))).map (fun v => (u8of lo, v))).toList.length
       else 0) + (paramList ctx (lo + 1)).length := by
  rw [paramList_ge ctx lo h]; split <;> simp

/-- The loop of `parameters`, from code `code` on. -/
theorem params_loop_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) :
    ∀ n (code : U32) (d : server.select.Draft), 255 - code.val = n → code.val ≤ 255 → DraftOk d →
      ∃ b d', server.select.parameters_loop d c.pools c.values c.explicit c.clients c.classes
          c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
          c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items p k r j prm code = ok (b, d') ∧ DraftOk d' ∧
        (b = true → itemsOf d' = itemsOf d ++ paramList { config := c, pool := p, key := k, request := r, joined := j, binding := prm } code.val) ∧
        (d.count.val + (paramList { config := c, pool := p, key := k, request := r, joined := j, binding := prm } code.val).length ≤ 160 →
          d.used.val + usedOf (paramList { config := c, pool := p, key := k, request := r, joined := j, binding := prm } code.val) ≤ 548 → b = true) := by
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
    rw [paramList_ge { config := c, pool := p, key := k, request := r, joined := j, binding := prm } code.val hlt']
    by_cases hs : selected (u8of code.val) = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨pk, hpk, hok, _⟩ := choice_spec h (u8of code.val)
      have hpk' : server.select.choice
          { config := { c with }, pool := p, key := k, request := r, joined := j, binding := prm }
          (u8of code.val) = ok pk := hpk
      rw [hpk', bind_ok, pickOf_eq _ _ pk hpk]
      obtain ⟨rpp⟩ :=
        push_pick_spec d { config := c, pool := p, key := k, request := r, joined := j, binding := prm } (u8of code.val) pk hd hok
      have hp1' : server.select.push_pick d
          { config := { c with }, pool := p, key := k, request := r, joined := j, binding := prm }
          (u8of code.val) pk =
          ok (rpp.ok_flag, rpp.draft') := rpp.result
      rw [hp1', bind_ok₂]
      cases hb1 : rpp.ok_flag with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨false, rpp.draft', rfl, ⟨rpp.draft_ok, fun hb => absurd hb (by simp), fun hfc hfu => ?_⟩⟩
        exfalso
        cases hv : pickBytes c prm pk with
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
        cases hv : pickBytes c prm pk with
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

/-- `parameters`: the draft gains `paramList` from code 1. -/
theorem parameters_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding)
    (d : server.select.Draft) (hd : DraftOk d) :
    ∃ b d', server.select.parameters d { config := c, pool := p, key := k, request := r, joined := j, binding := prm } = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf d ++ paramList { config := c, pool := p, key := k, request := r, joined := j, binding := prm } 1) ∧
      (d.count.val + (paramList { config := c, pool := p, key := k, request := r, joined := j, binding := prm } 1).length ≤ 160 →
        d.used.val + usedOf (paramList { config := c, pool := p, key := k, request := r, joined := j, binding := prm } 1) ≤ 548 → b = true) :=
  params_loop_spec h _ 1#u32 d rfl (by simp) hd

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
  · rw [ite_t _ _ hs]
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
            rw [u8of_self, ite_t _ _ hs, hp]
            simp
          · right; exact ih (lo + 1) (by omega) (by omega)
      exact key _ 1 rfl hc
  · rw [ite_f _ _ hs]
    apply optsOf_none
    intro x hx hxc
    have hm := paramList_mem ctx _ 1 rfl x hx
    rw [oct_inj hxc] at hm
    exact hs hm.2.2.1

end DhcpServerParams
