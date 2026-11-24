import DhcpEngineServerParams

/-! # Facts the DHCPACK to a DHCPINFORM needs

`selected_range`: the codes `parameters` carries are outside 50 to 61.
`rule_selected`: Table 3 lets every reply but a DHCPNAK carry them.
`want_some_selected`: with no binding (RFC 2131 section 3.4), a value the
rules choose is always for such a code: the configuration tables hold only
configuration codes other than T1 and T2, and the Host Requirements
defaults are configuration codes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerEncode DhcpServerParams

namespace DhcpServerInformFacts

theorem isConfigParam_range (t : UInt8) (h : Dhcp.isConfigParam t = true) (h58 : t.toNat ≠ 58)
    (h59 : t.toNat ≠ 59) : t.toNat ≠ 0 ∧ t.toNat ≠ 255 ∧ (t.toNat < 50 ∨ 61 < t.toNat) := by
  unfold Dhcp.isConfigParam at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e58 : (t == 58) = false := by
    rw [beq_eq_false_iff_ne]; intro he; apply h58; rw [he]; rfl
  have e59 : (t == 59) = false := by
    rw [beq_eq_false_iff_ne]; intro he; apply h59; rw [he]; rfl
  rw [e58, e59, Bool.or_false, Bool.or_false, Bool.not_eq_true', Bool.and_eq_false_iff] at h1
  have n0 : t.toNat ≠ 0 := by
    intro he; rw [bne_iff_ne] at h2; apply h2; exact UInt8.toNat.inj (by rw [he]; rfl)
  have n255 : t.toNat ≠ 255 := by
    intro he; rw [bne_iff_ne] at h3; apply h3; exact UInt8.toNat.inj (by rw [he]; rfl)
  refine ⟨n0, n255, ?_⟩
  rcases h1 with h1 | h1
  · left; have := of_decide_eq_false h1; omega
  · right; have := of_decide_eq_false h1; omega

theorem selected_range (code : U8) (h : selected code = true) :
    code.val ≠ 0 ∧ code.val ≠ 255 ∧ (code.val < 50 ∨ 61 < code.val) := by
  simp only [selected, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hc, h58⟩, h59⟩ := h
  have := isConfigParam_range (oct code) hc
    (fun he => h58 (UScalar.eq_of_val_eq (by change code.val = 58 at he; rw [he]; rfl)))
    (fun he => h59 (UScalar.eq_of_val_eq (by change code.val = 59 at he; rw [he]; rfl)))
  exact this

/-- Table 3 lets every reply but a DHCPNAK carry a configuration code. -/
theorem rule_config (s : Dhcp.ServerSend) (hs : ∀ q, s ≠ .nak q) (t : UInt8)
    (h : t.toNat < 50 ∨ 61 < t.toNat) : Dhcp.serverOptionRule s t = .may := by
  cases s with
  | nak q => exact absurd rfl (hs q)
  | _ =>
    unfold Dhcp.serverOptionRule
    dsimp only
    split <;> first | rfl | (rename_i heq; rw [heq] at h; omega)

/-! ## No binding: a chosen value is for a carried code -/

theorem paramOk_selected (vals : Slice U8) (code : U8) (sp : server.config.Span)
    (h : ParamOk vals code sp) : selected code = true := by
  simp [selected, h.config, h.not58, h.not59]

theorem sel_of_oct (code : U8) (t : UInt8) (h : oct code = t) (hs : selected code = true) :
    selected (DhcpRead.toW t) = true := by
  subst h; exact hs

theorem isSome_orElse {α : Type} (x y : Option α) (h : (x <|> y).isSome = true) :
    x.isSome = true ∨ y.isSome = true := by
  cases x <;> simp_all

/-- A value of a configuration table is for a carried code, or is a pool's
T1 or T2 (`poolTimerOf`). -/
theorem tables_some (c : server.config.Config) (hc : CfgOk c) (t : UInt8) :
    ((specCfg c).explicit t).isSome = true ∨
      (∃ key, ((specCfg c).perClient key t).isSome = true) ∨
      (∃ cls, ((specCfg c).perClass cls t).isSome = true) ∨
      (∃ net, ((specCfg c).perSubnet net t).isSome = true) →
    selected (DhcpRead.toW t) = true ∨ t = 58 ∨ t = 59 := by
  intro h
  rcases h with h | ⟨key, h⟩ | ⟨cls, h⟩ | ⟨net, h⟩
  · simp only [specCfg, Option.isSome_map, Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    have hp := List.find?_some hx
    simp only [beq_iff_eq] at hp
    exact Or.inl (sel_of_oct x.code t hp (paramOk_selected _ _ _ (hc.explicit x (List.mem_of_find?_eq_some hx))))
  · match key with
    | Dhcp.ClientKey.scoped s key =>
      simp only [specCfg, Option.isSome_map, Option.isSome_iff_exists] at h
      obtain ⟨x, hx⟩ := h
      have hp := List.find?_some hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact Or.inl (sel_of_oct x.code t hp.2
        (paramOk_selected _ _ _ (hc.clients x (List.mem_of_find?_eq_some hx)).2.2))
    | Dhcp.ClientKey.clientId _ => simp [specCfg] at h
    | Dhcp.ClientKey.hw _ _ => simp [specCfg] at h
  · simp only [specCfg, Option.isSome_map, Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    have hp := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl (sel_of_oct x.code t hp.2
      (paramOk_selected _ _ _ (hc.classes x (List.mem_of_find?_eq_some hx)).2))
  · simp only [specCfg] at h
    rcases isSome_orElse _ _ h with h | h
    · simp only [Option.isSome_map, Option.isSome_iff_exists] at h
      obtain ⟨x, hx⟩ := h
      have hp := List.find?_some hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact Or.inl (sel_of_oct x.code t hp.2
        (paramOk_selected _ _ _ (hc.subnets x (List.mem_of_find?_eq_some hx)).2))
    · -- only a pool's T1 and T2 are options 58 and 59
      unfold poolTimerOf at h
      split at h
      · by_cases h58 : t = 58
        · exact Or.inr (Or.inl h58)
        · by_cases h59 : t = 59
          · exact Or.inr (Or.inr h59)
          · simp [h58, h59] at h
      · simp at h

/-- A Host Requirements default is for a carried code. -/
theorem hostReq_some (c : server.config.Config) (net : Dhcp.IPv4) (t : UInt8)
    (h : ((specCfg c).hostReq net t).isSome = true) : selected (DhcpRead.toW t) = true := by
  unfold Dhcp.ServerConfig.hostReq at h
  split at h
  · simp only [Option.isSome_map, DhcpHostDefaults.subnetDefault] at h
    have ht : t.toNat = 28 ∨ t.toNat = 19 ∨ t.toNat = 20 ∨ t.toNat = 30 ∨ t.toNat = 36 ∨
        t.toNat = 38 ∨ t.toNat = 39 := by
      by_cases h28 : t.toNat = 28
      · exact Or.inl h28
      · simp only [h28, beq_iff_eq, ↓reduceIte, DhcpHostDefaults.hostRequirement] at h
        split at h <;> simp_all
    have hv : (DhcpRead.toW t).val = t.toNat := rfl
    simp only [selected, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show Dhcp.isConfigParam t = true
      unfold Dhcp.isConfigParam
      rcases ht with h | h | h | h | h | h | h <;>
        (have : t = UInt8.ofNat t.toNat := by simp
         rw [this, h]; decide)
    · intro he; have := congrArg UScalar.val he; rw [hv] at this
      rcases ht with h | h | h | h | h | h | h <;> rw [h] at this <;> exact absurd this (by decide)
    · intro he; have := congrArg UScalar.val he; rw [hv] at this
      rcases ht with h | h | h | h | h | h | h <;> rw [h] at this <;> exact absurd this (by decide)
  · simp at h

/-- With no binding, a value the rules choose is for a carried code. -/
theorem want_some_selected (c : server.config.Config) (hc : CfgOk c) (net : Dhcp.IPv4)
    (m : Dhcp.Message) (t : UInt8) (h : (wantOf c none net m t).isSome = true) :
    selected (DhcpRead.toW t) = true ∨ t = 58 ∨ t = 59 := by
  have tab := tables_some c hc t
  unfold wantOf Dhcp.ServerConfig.configured Dhcp.ServerConfig.later at h
  split at h
  · simp only [Option.bind_none] at h
    rcases isSome_orElse _ _ h with h | h
    · rcases isSome_orElse _ _ h with h | h
      · exact tab (Or.inr (Or.inl ⟨_, h⟩))
      · rcases isSome_orElse _ _ h with h | h
        · cases hcl : m.opts 60 with
          | none => rw [hcl] at h; simp at h
          | some cls =>
            rw [hcl] at h
            simp only [Option.bind_some] at h
            split at h
            · exact tab (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
            · simp at h
        · rcases isSome_orElse _ _ h with h | h
          · exact tab (Or.inr (Or.inr (Or.inr ⟨_, h⟩)))
          · rcases isSome_orElse _ _ h with h | h
            · simp at h
            · exact tab (Or.inl h)
    · exact Or.inl (hostReq_some c net t h)
  · simp only [Option.bind_none] at h
    rcases isSome_orElse _ _ h with h | h
    · simp at h
    · rcases isSome_orElse _ _ h with h | h
      · exact tab (Or.inr (Or.inl ⟨_, h⟩))
      · rcases isSome_orElse _ _ h with h | h
        · cases hcl : m.opts 60 with
          | none => rw [hcl] at h; simp at h
          | some cls =>
            rw [hcl] at h
            simp only [Option.bind_some] at h
            split at h
            · exact tab (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
            · simp at h
        · split at h
          · rename_i x hx
            split at h
            · simp at h
            · exact tab (Or.inr (Or.inr (Or.inr ⟨_, by rw [hx]; rfl⟩)))
          · simp at h

end DhcpServerInformFacts
