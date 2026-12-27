import DhcpEngine.Lemmas.Server.Bcast
import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Lemmas.Server.Reply.Msg

/-! # Where a value with no binding comes from

`want_from`: with no binding (a DHCPINFORM, RFC 2131 section 3.4), a value
the RFC 2131 section 4.3.1 rules choose for a client of pool `p` is a value
configured for the pool (`allSpans`), the Host Requirements default (`hostReq`)
or the pool's mask. From it:
`want_kind` (the value meets RFC 2132 for its code: `option_valid` checked
the configured ones, the defaults and the mask are well formed) and `want_bcast` (a
broadcast address beside a mask is one `fits` checked). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerEncode DhcpServerHostReq DhcpServerBcast

namespace DhcpServerWant

/-- A value configured for a code on pool `p`, the Host Requirements default,
or the pool's mask. -/
def FromCfg (c : server.config.Config) (p : Usize) (hp : p.val < c.pools.val.length)
    (net : Dhcp.IPv4) (t : UInt8) (x : Dhcp.Bytes) : Prop :=
  (∃ code sp, oct code = t ∧ sp ∈ allSpans c p code ∧ x = spanOf c.values.val sp) ∨
    (specCfg c).hostReq net t = some x ∨
    (t = 1 ∧ x = DhcpHostDefaults.wordBytes (ip (c.pools.val[p.val]'hp).mask))

theorem mem_allSpans_explicit (c : server.config.Config) (p : Usize) (r : server.config.Param)
    (hr : r ∈ c.explicit.val) : r.value ∈ allSpans c p r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inl ⟨r, ⟨hr, by simp⟩, rfl⟩

theorem mem_allSpans_clients (c : server.config.Config) (r : server.config.ClientParam)
    (hr : r ∈ c.clients.val) : r.value ∈ allSpans c r.pool r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inl ⟨r, ⟨hr, by simp⟩, rfl⟩)

theorem mem_allSpans_classes (c : server.config.Config) (p : Usize) (r : server.config.ClassParam)
    (hr : r ∈ c.classes.val) : r.value ∈ allSpans c p r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inr (Or.inl ⟨r, ⟨hr, by simp⟩, rfl⟩))

theorem mem_allSpans_subnets (c : server.config.Config) (r : server.config.SubnetParam)
    (hr : r ∈ c.subnets.val) : r.value ∈ allSpans c r.pool r.code := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inr (Or.inr ⟨r, ⟨hr, by simp⟩, rfl⟩))

theorem want_from (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4)
    (hnet : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'hp).network) (m : Dhcp.Message)
    (t : UInt8) (x : Dhcp.Bytes) (h : wantOf c none net m t = some x) : FromCfg c p hp net t x := by
  have hrow : ∀ i : Usize, networkOf c.pools.val i = some ((specCfg c).subnetOf net) → i = p :=
    fun i hi => by
      have := networkOf_eq c hc p hp i
      rw [← hnet, hi, beq_self_eq_true] at this
      exact beq_iff_eq.1 this.symm
  have hexp : ∀ x, (specCfg c).explicit t = some x → FromCfg c p hp net t x := by
    intro x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hc : oct r.code = t := by simpa using List.find?_some hr
    exact Or.inl ⟨r.code, r.value, hc, ⟨mem_allSpans_explicit c p r (List.mem_of_find?_eq_some hr), rfl⟩⟩
  have hcli : ∀ key x, (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) key) t = some x →
      FromCfg c p hp net t x := by
    intro key x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hq := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    exact Or.inl ⟨r.code, r.value, hq.2, hrow r.pool hq.1.1 ▸
      mem_allSpans_clients c r (List.mem_of_find?_eq_some hr), rfl⟩
  have hcls : ∀ cls x, (specCfg c).perClass cls t = some x → FromCfg c p hp net t x := by
    intro cls x hx
    simp only [specCfg, Option.map_eq_some_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hq := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    exact Or.inl ⟨r.code, r.value, hq.2, mem_allSpans_classes c p r (List.mem_of_find?_eq_some hr), rfl⟩
  have hsub : ∀ x, (specCfg c).perSubnet ((specCfg c).subnetOf net) t = some x →
      FromCfg c p hp net t x := by
    intro x hx
    rcases perSubnet_some hx with ⟨r, hr, hpool, hcode, rfl⟩ | ⟨h1, q, hq, hqn, rfl⟩
    · exact Or.inl ⟨r.code, r.value, hcode, hrow r.pool hpool ▸ mem_allSpans_subnets c r hr, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      obtain rfl := networks_distinct c hc i p.val hi hp (hqn.trans hnet)
      exact Or.inr (Or.inr ⟨h1, rfl⟩)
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
    | some y => rw [h3] at h; simp at h; subst h; exact hsub _ h3
    | none =>
    rw [h3] at h
    cases h4 : (specCfg c).explicit t with
    | some y => rw [h4] at h; simp at h; subst h; exact hexp _ h4
    | none => rw [h4] at h; simp at h; exact Or.inr (Or.inl h)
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
      · simp [he] at h; subst h; exact hsub _ h3
    | none => rw [h3] at h; simp at h

/-- A value from the configuration meets RFC 2132 for its code. -/
theorem want_kind (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4) (t : UInt8)
    (x : Dhcp.Bytes) (h : FromCfg c p hp net t x) :
    ∀ k, Dhcp.kindOf t = some k → (k.decode x).isSome = true := by
  intro k hk
  rcases h with ⟨code, sp, hct, ⟨hsp, rfl⟩⟩ | h | ⟨rfl, rfl⟩
  · have hpo := allSpans_ok c hc p code sp hsp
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
  · rw [show Dhcp.kindOf 1 = some .subnetMask from rfl, Option.some.injEq] at hk
    subst hk
    exact mask_decode _ (hc.mask _ (List.getElem_mem hp)).1 (hc.mask _ (List.getElem_mem hp)).2

/-- The rules always choose a subnet mask: Host Requirements gives none, and
the pool's is the subnet's when no row gives one. -/
theorem want_mask (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4)
    (hnet : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'hp).network) (m : Dhcp.Message) :
    wantOf c none net m 1 ≠ none := by
  have hsub : (specCfg c).perSubnet ((specCfg c).subnetOf net) 1 ≠ none := by
    rw [hnet]
    simp [specCfg, pool_find c hc p hp]
  have hreq : (specCfg c).hostReq net 1 = none := by
    simp [Dhcp.ServerConfig.hostReq, DhcpHostDefaults.subnetDefault, DhcpHostDefaults.hostRequirement]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hsub
  unfold wantOf Dhcp.ServerConfig.configured Dhcp.ServerConfig.later
  simp only [hy, hreq]
  split <;> simp

/-- A broadcast address the rules choose is legal under the mask they
choose beside it. -/
theorem want_bcast (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4)
    (hnet : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'hp).network) (m : Dhcp.Message)
    (x : Dhcp.Bytes) (hx : wantOf c none net m 28 = some x) :
    Dhcp.legalBroadcast ((wantOf c none net m 1).map (fun y => Dhcp.word32 y 0))
      (Dhcp.word32 x 0) = true := by
  have hlegal : LegalB c p hp (Dhcp.word32 x 0) := by
    rcases want_from c hc p hp net hnet m 28 x hx with ⟨code, sp, hct, ⟨hsp, rfl⟩⟩ | h | ⟨h, -⟩
    · have : code = 28#u8 := oct_inj (by rw [hct]; rfl)
      subst this
      exact (fits_bcast c hc p hp).1 sp hsp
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
        exact (fits_bcast c hc p hp).2 hrec
      · simp at h
    · exact absurd h (by decide)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (want_mask c hc p hp net hnet m)
  rw [hy, Option.map_some]
  rcases want_from c hc p hp net hnet m 1 y hy with ⟨code, sp, hct, ⟨hsp, rfl⟩⟩ | h | ⟨-, rfl⟩
  · have : code = 1#u8 := oct_inj (by rw [hct]; rfl)
    subst this
    exact hlegal.2 sp hsp
  · unfold Dhcp.ServerConfig.hostReq at h
    split at h
    · simp [DhcpHostDefaults.subnetDefault, DhcpHostDefaults.hostRequirement] at h
    · simp at h
  · rw [word32_wordBytes]
    exact hlegal.1

end DhcpServerWant
