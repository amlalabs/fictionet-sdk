import DhcpEngineServerEncodeOk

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
  DhcpServerChoice DhcpServerEncode DhcpServerParams DhcpServerHostReq DhcpServerBudget
  DhcpServerBcast DhcpServerFit DhcpServerInformFacts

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
    exact Or.inl ⟨r.code, r.value, hc, mem_allSpans_explicit c r (List.mem_of_find?_eq_some hr), rfl⟩
  have hcli : ∀ k x, (specCfg c).perClient k t = some x → FromCfg c net t x := by
    intro k x hx
    match k with
    | Dhcp.ClientKey.scoped s key =>
      simp only [specCfg, Option.map_eq_some_iff] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hp := List.find?_some hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact Or.inl ⟨r.code, r.value, hp.2, mem_allSpans_clients c r (List.mem_of_find?_eq_some hr), rfl⟩
    | Dhcp.ClientKey.clientId _ => simp [specCfg] at hx
    | Dhcp.ClientKey.hw _ _ => simp [specCfg] at hx
  have hcls : ∀ cls x, (specCfg c).perClass cls t = some x → FromCfg c net t x := by
    intro cls x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl ⟨r.code, r.value, hp.2, mem_allSpans_classes c r (List.mem_of_find?_eq_some hr), rfl⟩
  have hsub : ∀ s x, (specCfg c).perSubnet s t = some x → FromCfg c net t x := by
    intro s x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl ⟨r.code, r.value, hp.2, mem_allSpans_subnets c r (List.mem_of_find?_eq_some hr), rfl⟩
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

end DhcpServerWant
