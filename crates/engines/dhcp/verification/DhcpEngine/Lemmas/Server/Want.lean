import DhcpEngine.Lemmas.Server.Bcast
import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Lemmas.Server.Reply.Msg

/-! # Where a value with no binding comes from

`want_from`: with no binding (a DHCPINFORM, RFC 2131 section 3.4), a value
the RFC 2131 section 4.3.1 rules choose is a configured value of its code
(`allSpans`) or the Host Requirements default (`hostReq`). From it:
`want_kind` (the value meets RFC 2132 for its code: `option_valid` checked
the configured ones, the defaults are well formed) and `want_bcast` (a
broadcast address beside a mask is one `fits` checked). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerEncode DhcpServerHostReq DhcpServerBcast

namespace DhcpServerWant

/-- A configured value of a code, or the Host Requirements default. -/
def FromCfg (c : server.config.Config) (net : Dhcp.IPv4) (t : UInt8) (x : Dhcp.Bytes) : Prop :=
  (∃ code sp, oct code = t ∧ sp ∈ allSpans c code ∧ x = spanOf c.values.val sp) ∨
    (specCfg c).hostReq net t = some x

theorem mem_allSpans_explicit (c : server.config.Config) (r : server.config.Param)
    (hr : r ∈ c.explicit.val) : r.value ∈ allSpans c r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inl ⟨r, ⟨hr, by simp⟩, rfl⟩

theorem mem_allSpans_clients (c : server.config.Config) (r : server.config.ClientParam)
    (hr : r ∈ c.clients.val) : r.value ∈ allSpans c r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inl ⟨r, ⟨hr, by simp⟩, rfl⟩)

theorem mem_allSpans_classes (c : server.config.Config) (r : server.config.ClassParam)
    (hr : r ∈ c.classes.val) : r.value ∈ allSpans c r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inr (Or.inl ⟨r, ⟨hr, by simp⟩, rfl⟩))

theorem mem_allSpans_subnets (c : server.config.Config) (r : server.config.SubnetParam)
    (hr : r ∈ c.subnets.val) : r.value ∈ allSpans c r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inr (Or.inr ⟨r, ⟨hr, by simp⟩, rfl⟩))

theorem want_from (c : server.config.Config) (net : Dhcp.IPv4) (m : Dhcp.Message) (t : UInt8)
    (x : Dhcp.Bytes) (h : wantOf c none net m t = some x) : FromCfg c net t x := by
  have hexp : ∀ x, (specCfg c).explicit t = some x → FromCfg c net t x := by
    intro x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hc : oct r.code = t := by simpa using List.find?_some hr
    exact Or.inl ⟨r.code, r.value, hc, ⟨mem_allSpans_explicit c r (List.mem_of_find?_eq_some hr), rfl⟩⟩
  have hcli : ∀ k x, (specCfg c).perClient k t = some x → FromCfg c net t x := by
    intro k x hx
    match k with
    | Dhcp.ClientKey.scoped s key =>
      simp only [specCfg, Option.map_eq_some_iff] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hp := List.find?_some hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact Or.inl ⟨r.code, r.value, hp.2, ⟨mem_allSpans_clients c r (List.mem_of_find?_eq_some hr), rfl⟩⟩
    | Dhcp.ClientKey.clientId _ => simp [specCfg] at hx
    | Dhcp.ClientKey.hw _ _ => simp [specCfg] at hx
  have hcls : ∀ cls x, (specCfg c).perClass cls t = some x → FromCfg c net t x := by
    intro cls x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl ⟨r.code, r.value, hp.2, ⟨mem_allSpans_classes c r (List.mem_of_find?_eq_some hr), rfl⟩⟩
  have hsub : ∀ s x, (specCfg c).perSubnet s t = some x → FromCfg c net t x := by
    intro s x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl ⟨r.code, r.value, hp.2, ⟨mem_allSpans_subnets c r (List.mem_of_find?_eq_some hr), rfl⟩⟩
  unfold wantOf Dhcp.ServerConfig.configured Dhcp.ServerConfig.later at h
  simp only [Option.bind_none] at h
  split at h
  · cases h1 : (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) t with
    | some y => rw [h1] at h; simp at h; subst h; exact hcli _ _ h1
    | none =>
    rw [h1] at h
    cases h2 : (m.opts 60).bind (fun cls =>
        if (specCfg c).understandsClass cls then (specCfg c).perClass cls t else none) with
    | some y =>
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
    cases h3 : (specCfg c).perSubnet ((specCfg c).subnetOf net) t with
    | some y => rw [h3] at h; simp at h; subst h; exact hsub _ _ h3
    | none =>
    rw [h3] at h
    cases h4 : (specCfg c).explicit t with
    | some y => rw [h4] at h; simp at h; subst h; exact hexp _ h4
    | none => rw [h4] at h; simp at h; exact Or.inr h
  · cases h1 : (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) t with
    | some y => rw [h1] at h; simp at h; subst h; exact hcli _ _ h1
    | none =>
    rw [h1] at h
    cases h2 : (m.opts 60).bind (fun cls =>
        if (specCfg c).understandsClass cls then (specCfg c).perClass cls t else none) with
    | some y =>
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
    cases h3 : (specCfg c).perSubnet ((specCfg c).subnetOf net) t with
    | some y =>
      rw [h3] at h
      by_cases he : (specCfg c).hostReq net t = some y
      · simp [he] at h
      · simp [he] at h; subst h; exact hsub _ _ h3
    | none => rw [h3] at h; simp at h

/-- A value from the configuration meets RFC 2132 for its code. -/
theorem want_kind (c : server.config.Config) (hc : CfgOk c) (net : Dhcp.IPv4) (t : UInt8)
    (x : Dhcp.Bytes) (h : FromCfg c net t x) :
    ∀ k, Dhcp.kindOf t = some k → (k.decode x).isSome = true := by
  intro k hk
  rcases h with ⟨code, sp, hct, ⟨hsp, rfl⟩⟩ | h
  · have hpo := allSpans_ok c hc code sp hsp
    obtain ⟨s, hs, hsv⟩ := octets_spec c.values sp hpo.inside
    have hv := hpo.valid s hs
    rw [DhcpRfc.option_valid_rfc code s (by
      have := DhcpEncode.usize_max_ge_2_32; have := hpo.len
      rw [hsv]; unfold spanList; simp; omega), Result.ok.injEq] at hv
    have hk' : Dhcp.kindOf { toBitVec := code.bv } = some k := by rw [← hk, ← hct]; rfl
    simp only [hk'] at hv
    have hx : spanOf c.values.val sp = List.map (fun x => { toBitVec := x.bv }) s.val := by
      rw [hsv]; rfl
    rw [hx]; exact hv
  · unfold Dhcp.ServerConfig.hostReq at h
    split at h
    · simp only [Option.map_eq_some_iff, DhcpHostDefaults.subnetDefault] at h
      obtain ⟨v, hv, rfl⟩ := h
      by_cases h28 : t.toNat = 28
      · simp only [h28, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
        subst hv
        have ht : t = 28 := UInt8.toNat.inj (by rw [h28]; rfl)
        subst ht
        have : k = .addr := by simp [Dhcp.kindOf] at hk; exact hk.symm
        subst this
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpHostDefaults.Value.bytes,
          DhcpHostDefaults.wordBytes]
      · have hne : (t.toNat == 28) = false := by simpa using h28
        simp only [hne, Bool.false_eq_true, ↓reduceIte, DhcpHostDefaults.hostRequirement] at hv
        split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
          rename_i heq <;>
          (have ht : t = UInt8.ofNat t.toNat := by simp
           rw [ht, heq] at hk
           simp [Dhcp.kindOf] at hk
           subst hk
           simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpHostDefaults.Value.bytes,
             DhcpHostDefaults.wordBytes]
           try rfl)
    · simp at h

/-- A broadcast address the rules choose is legal under the mask they
choose beside it. -/
theorem want_bcast (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4)
    (hnet : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'hp).network) (m : Dhcp.Message)
    (x : Dhcp.Bytes) (hx : wantOf c none net m 28 = some x) :
    Dhcp.legalBroadcast ((wantOf c none net m 1).map (fun y => Dhcp.word32 y 0))
      (Dhcp.word32 x 0) = true := by
  have hlegal : LegalB c (Dhcp.word32 x 0) := by
    rcases want_from c net m 28 x hx with ⟨code, sp, hct, ⟨hsp, rfl⟩⟩ | h
    · have : code = 28#u8 := oct_inj (by rw [hct]; rfl)
      subst this
      exact (fits_bcast c hc).1 sp hsp
    · unfold Dhcp.ServerConfig.hostReq at h
      split at h
      · rename_i hrec
        simp only [Option.map_eq_some_iff, DhcpHostDefaults.subnetDefault] at h
        obtain ⟨v, hv, rfl⟩ := h
        simp only [show (28 : UInt8).toNat = 28 from rfl, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq] at hv
        subst hv
        rw [hnet, subnetMask_eq c hc p hp]
        simp only [DhcpHostDefaults.Value.bytes, DhcpHostDefaults.broadcastAddress,
          word32_wordBytes, ← ip_or_not]
        exact (fits_bcast c hc).2 hrec p.val hp
      · simp at h
  cases hm : wantOf c none net m 1 with
  | none => exact hlegal.1
  | some y =>
    simp only [Option.map_some]
    rcases want_from c net m 1 y hm with ⟨code, sp, hct, ⟨hsp, rfl⟩⟩ | h
    · have : code = 1#u8 := oct_inj (by rw [hct]; rfl)
      subst this
      exact hlegal.2 sp hsp
    · unfold Dhcp.ServerConfig.hostReq at h
      split at h
      · simp [DhcpHostDefaults.subnetDefault, DhcpHostDefaults.hostRequirement] at h
      · simp at h

end DhcpServerWant
