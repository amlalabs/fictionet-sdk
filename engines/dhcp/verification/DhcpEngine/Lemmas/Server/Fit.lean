import DhcpEngine.Lemmas.Server.Budget
import DhcpEngine.Lemmas.Server.Inform.Facts

/-! # Every DHCPACK to a DHCPINFORM fits (`budget::sizes_fit`)

`want_len`: a value the rules choose for a code with no binding is a
configured value of the code or its Host Requirements default, so it takes
at most `costOf` octets with its code and length octets.
`paramList_fits`: the parameters a DHCPACK to a DHCPINFORM carries take at
most `sumCost` octets in all, which `sizes_spec` bounds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerParams DhcpServerHostReq DhcpServerBudget DhcpServerInformFacts

namespace DhcpServerFit

theorem spanOf_length (vals : Slice U8) (sp : server.config.Span) (h : SpanIn vals sp) :
    (spanOf vals.val sp).length = sp.length.val := by
  unfold SpanIn at h
  simp [spanOf, octs, List.length_take, List.length_drop]
  omega

/-- The parts of `costOf`. -/
theorem cost_ge (c : server.config.Config) (code : U8) (L : Nat)
    (h : L ≤ longestOf c.explicit.val code (·.code) (·.value.length.val) 0 ∨
      L ≤ longestOf c.clients.val code (·.code) (·.value.length.val) 0 ∨
      L ≤ longestOf c.classes.val code (·.code) (·.value.length.val) 0 ∨
      L ≤ longestOf c.subnets.val code (·.code) (·.value.length.val) 0 ∨
      L ≤ defLongest c code) (hL : 1 ≤ L) :
    L + 1 ≤ costOf c code := by
  unfold costOf
  dsimp only
  split <;> omega

theorem row_len {α : Type} (l : List α) (code : U8) (cd : α → U8) (v : α → server.config.Span)
    (vals : Slice U8) (hin : ∀ r ∈ l, SpanIn vals (v r)) (t : UInt8) (ht : oct code = t)
    (pr : α → Bool) (hpr : ∀ r, pr r = true → oct (cd r) = t) (x : Dhcp.Bytes)
    (h : (l.find? pr).map (fun r => spanOf vals.val (v r)) = some x) :
    x.length + 1 ≤ longestOf l code cd (fun r => (v r).length.val) 0 := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hr
  have hc : cd r = code := oct_inj ((hpr r (List.find?_some hr)).trans ht.symm)
  rw [spanOf_length vals _ (hin r hm)]
  exact longestOf_ge l code cd (fun r => (v r).length.val) 0 r hm hc

/-- A value the rules choose with no binding fits its cost. -/
theorem want_len (c : server.config.Config) (hc : CfgOk c) (net : Dhcp.IPv4) (m : Dhcp.Message)
    (code : U8) (v : Dhcp.Bytes) (h : wantOf c none net m (oct code) = some v) :
    v.length + 2 ≤ costOf c code := by
  have hexp : ∀ x, (specCfg c).explicit (oct code) = some x → x.length + 2 ≤ costOf c code := by
    intro x hx
    have := row_len c.explicit.val code (·.code) (·.value) c.values
      (fun r hr => (hc.explicit r hr).inside) (oct code) rfl _ (fun r h => by simpa using h) x hx
    exact cost_ge c code _ (Or.inl this) (by omega)
  have hcli : ∀ k x, (specCfg c).perClient k (oct code) = some x → x.length + 2 ≤ costOf c code := by
    intro k x hx
    match k with
    | Dhcp.ClientKey.scoped s key =>
      have := row_len c.clients.val code (·.code) (·.value) c.values
        (fun r hr => (hc.clients r hr).2.2.inside) (oct code) rfl _
        (fun r h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2) x hx
      exact cost_ge c code _ (Or.inr (Or.inl this)) (by omega)
    | Dhcp.ClientKey.clientId _ => simp [specCfg] at hx
    | Dhcp.ClientKey.hw _ _ => simp [specCfg] at hx
  have hcls : ∀ cls x, (specCfg c).perClass cls (oct code) = some x → x.length + 2 ≤ costOf c code := by
    intro cls x hx
    have := row_len c.classes.val code (·.code) (·.value) c.values
      (fun r hr => (hc.classes r hr).2.inside) (oct code) rfl _
      (fun r h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2) x hx
    exact cost_ge c code _ (Or.inr (Or.inr (Or.inl this))) (by omega)
  have hsub : ∀ s x, (specCfg c).perSubnet s (oct code) = some x → x.length + 2 ≤ costOf c code := by
    intro s x hx
    have := row_len c.subnets.val code (·.code) (·.value) c.values
      (fun r hr => (hc.subnets r hr).2.inside) (oct code) rfl _
      (fun r h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2) x hx
    exact cost_ge c code _ (Or.inr (Or.inr (Or.inr (Or.inl this)))) (by omega)
  have hhr : ∀ x, (specCfg c).hostReq net (oct code) = some x → x.length + 2 ≤ costOf c code := by
    intro x hx
    unfold Dhcp.ServerConfig.hostReq at hx
    split at hx
    · rename_i hrec
      have hrec' : codesHas c.recognized (oct code) = true := hrec
      simp only [Option.map_eq_some_iff, DhcpHostDefaults.subnetDefault] at hx
      obtain ⟨val, hv, rfl⟩ := hx
      have hdl : val.bytes.length + 1 ≤ defLongest c code := by
        unfold defLongest
        rw [hrec']
        simp only [↓reduceIte]
        by_cases h28 : code = 28#u8
        · subst h28
          simp only [show (oct 28#u8).toNat = 28 from rfl, beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hv
          subst hv
          simp [DhcpHostDefaults.Value.bytes, DhcpHostDefaults.wordBytes]
        · have hne : ((oct code).toNat == 28) = false := by
            have : (oct code).toNat ≠ 28 := fun he => h28 (UScalar.eq_of_val_eq (by
              change code.val = 28 at he; rw [he]; rfl))
            simpa using this
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hv
          rw [ite_f _ _ h28]
          unfold hrLongest
          have hoct : (oct code).toNat = code.val := rfl
          have hctx : (specCfg c).hostContext = ctxOf c.host := rfl
          rw [hoct, hctx] at hv
          rw [hv]
          simp
      have := cost_ge c code _ (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) (by omega)
      omega
    · simp at hx
  unfold wantOf Dhcp.ServerConfig.configured Dhcp.ServerConfig.later at h
  simp only [Option.bind_none] at h
  split at h
  · cases h1 : (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) (oct code) with
    | some x => rw [h1] at h; simp at h; subst h; exact hcli _ _ h1
    | none =>
    rw [h1] at h
    cases h2 : (m.opts 60).bind (fun cls =>
        if (specCfg c).understandsClass cls then (specCfg c).perClass cls (oct code) else none) with
    | some x =>
      rw [h2] at h; simp at h; subst h
      cases hcl : m.opts 60 with
      | none => rw [hcl] at h2; simp at h2
      | some cls =>
        rw [hcl] at h2
        simp only [Option.bind_some] at h2
        split at h2
        · exact hcls _ _ h2
        · simp at h2
    | none =>
    rw [h2] at h
    cases h3 : (specCfg c).perSubnet ((specCfg c).subnetOf net) (oct code) with
    | some x => rw [h3] at h; simp at h; subst h; exact hsub _ _ h3
    | none =>
    rw [h3] at h
    cases h4 : (specCfg c).explicit (oct code) with
    | some x => rw [h4] at h; simp at h; subst h; exact hexp _ h4
    | none => rw [h4] at h; simp at h; exact hhr _ h
  · cases h1 : (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) (oct code) with
    | some x => rw [h1] at h; simp at h; subst h; exact hcli _ _ h1
    | none =>
    rw [h1] at h
    cases h2 : (m.opts 60).bind (fun cls =>
        if (specCfg c).understandsClass cls then (specCfg c).perClass cls (oct code) else none) with
    | some x =>
      rw [h2] at h; simp at h; subst h
      cases hcl : m.opts 60 with
      | none => rw [hcl] at h2; simp at h2
      | some cls =>
        rw [hcl] at h2
        simp only [Option.bind_some] at h2
        split at h2
        · exact hcls _ _ h2
        · simp at h2
    | none =>
    rw [h2] at h
    cases h3 : (specCfg c).perSubnet ((specCfg c).subnetOf net) (oct code) with
    | some x =>
      rw [h3] at h
      by_cases he : (specCfg c).hostReq net (oct code) = some x
      · simp [he] at h
      · simp [he] at h; subst h; exact hsub _ _ h3
    | none => rw [h3] at h; simp at h

/-- The parameters of a DHCPACK to a DHCPINFORM fit `sumCost`. -/
theorem paramList_cost {c p k r j m net} (h : Sel c p k r j server.Params.EMPTY m net none) :
    ∀ n lo, 255 - lo = n →
      usedOf (paramList { config := c, pool := p, key := k, request := r, joined := j, binding := server.Params.EMPTY } lo) +
        2 * (paramList { config := c, pool := p, key := k, request := r, joined := j, binding := server.Params.EMPTY } lo).length ≤ sumCost c lo := by
  intro n
  induction n with
  | zero =>
    intro lo hn
    rw [show paramList { config := c, pool := p, key := k, request := r, joined := j, binding := server.Params.EMPTY } lo = [] by simp [paramList]; omega]
    simp [usedOf]
  | succ n ih =>
    intro lo hn
    have hlo : lo < 255 := by omega
    rw [paramList_ge _ lo hlo, sumCost_step c lo hlo, usedOf_append, List.length_append]
    have hrest := ih (lo + 1) (by omega)
    split
    · cases hp : pickBytes c server.Params.EMPTY (pickOf { config := c, pool := p, key := k, request := r, joined := j, binding := server.Params.EMPTY } (u8of lo)) with
      | none =>
        simp only [Option.map_none, Option.toList_none]
        simp [usedOf] at hrest ⊢; omega
      | some v =>
        simp only [Option.map_some, Option.toList_some]
        obtain ⟨pk, hpk, -, hb⟩ := choice_spec h (u8of lo)
        rw [pickOf_eq _ _ pk hpk] at hp
        change Option.map octs (pickBytes c server.Params.EMPTY pk) = _ at hb
        rw [hp, Option.map_some] at hb
        have hl := want_len c h.cfg net m (u8of lo) (octs v) hb.symm
        have hlen : (octs v).length = v.length := by simp [octs]
        rw [hlen] at hl
        simp only [usedOf_cons, usedOf_nil, List.length_singleton]
        omega
    · simp only [usedOf_nil, List.length_nil]
      omega

end DhcpServerFit
