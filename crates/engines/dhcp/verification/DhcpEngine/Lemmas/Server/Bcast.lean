import DhcpEngine.Effect.Values.ValidLoops
import DhcpEngine.Lemmas.Server.HostReq
import DhcpEngine.Effect.Server.Budget.CountAll
import DhcpEngine.Effect.Server.Budget.NthSpan
import DhcpEngine.Effect.Server.Budget.BroadcastLegal
import DhcpEngine.Effect.Server.Budget.ConfiguredBroadcastsLegal
import DhcpEngine.Effect.Server.Budget.DefaultBroadcastsLegal
import DhcpEngine.Effect.Server.Budget.Fits

/-! # What `budget`'s broadcast checks establish (`crates/engines/dhcp/src/server/budget.rs`)

`configured_broadcasts_legal` and `default_broadcasts_legal` test every
broadcast address the configuration can put in a reply (option 28: every
configured value, and each pool's subnet broadcast when the server
recognizes the code) against every subnet mask it can put beside it
(option 1: every configured value), with `legal_broadcast` (RFC 2132
section 5.3, RFC 1122 section 3.2.1.3). `nth_span` reads the configured
values of a code across the tables in order (`allSpans`); `count_all`
counts them. The facts are read from the effect lemmas of the four
checks (`Effect/Server/Budget/`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerHostReq

namespace DhcpServerBcast

/-- `nth_span`: the `i`th configured value of a code. -/
theorem nth_span_spec (c : server.config.Config) (code : U8) (i : Usize)
    (hi : i.val < (allSpans c code).length) :
    server.budget.nth_span c code i = ok ((allSpans c code)[i.val]'hi) :=
  DhcpServerBudget.nth_span_at c code i hi

/-- `count_all`: the number of configured values of a code. -/
theorem count_all_spec (c : server.config.Config) (code : U8) (x : Usize)
    (h : server.budget.count_all c code = ok x) : x.val = (allSpans c code).length := by
  rw [DhcpServerBudget.count_all_val c code x h]
  simp [allSpans, DhcpServerBudget.countOf]
  omega

/-- Every configured value of a code lies in a table. -/
theorem allSpans_mem (c : server.config.Config) (code : U8) (sp : server.config.Span)
    (h : sp ∈ allSpans c code) :
    (∃ r ∈ c.explicit.val, r.code = code ∧ r.value = sp) ∨
    (∃ r ∈ c.clients.val, r.code = code ∧ r.value = sp) ∨
    (∃ r ∈ c.classes.val, r.code = code ∧ r.value = sp) ∨
    (∃ r ∈ c.subnets.val, r.code = code ∧ r.value = sp) := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at h
  rcases h with ⟨r, ⟨hr, hc⟩, rfl⟩ | ⟨r, ⟨hr, hc⟩, rfl⟩ | ⟨r, ⟨hr, hc⟩, rfl⟩ | ⟨r, ⟨hr, hc⟩, rfl⟩
  · exact Or.inl ⟨r, hr, hc, rfl⟩
  · exact Or.inr (Or.inl ⟨r, hr, hc, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hc, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, hr, hc, rfl⟩))

theorem allSpans_ok (c : server.config.Config) (hc : CfgOk c) (code : U8) (sp : server.config.Span)
    (h : sp ∈ allSpans c code) : ParamOk c.values code sp := by
  rcases allSpans_mem c code sp h with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ |
    ⟨r, hr, rfl, rfl⟩
  · exact hc.explicit r hr
  · exact (hc.clients r hr).param
  · exact (hc.classes r hr).param
  · exact (hc.subnets r hr).param

/-- A configured address or mask is four octets. -/
theorem span4 (vals : Slice U8) (code : U8) (sp : server.config.Span) (h : ParamOk vals code sp)
    (hcode : code = 28#u8 ∨ code = 1#u8) : sp.length.val = 4 := by
  obtain ⟨s, hs, hsv⟩ := octets_spec vals sp h.inside
  have hv := h.valid s hs
  have hsl : s.val.length = sp.length.val := by
    rw [hsv]; have := h.inside; unfold SpanIn at this
    simp [spanList, List.length_take, List.length_drop]; omega
  rw [DhcpRfc.option_valid_rfc code s (by
    have := DhcpEncode.usize_max_ge_2_32; have := h.len; omega), Result.ok.injEq] at hv
  rcases hcode with rfl | rfl
  · have hk : Dhcp.kindOf { toBitVec := (28#u8 : U8).bv } = some .addr := rfl
    simp only [hk] at hv
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk] at hv
    by_contra hne
    have hl : s.val.length ≠ 4 := by omega
    simp [hl] at hv
  · have hk : Dhcp.kindOf { toBitVec := (1#u8 : U8).bv } = some .subnetMask := rfl
    simp only [hk] at hv
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk] at hv
    by_contra hne
    have hl : s.val.length ≠ 4 := by omega
    simp [hl] at hv

/-- `word` of a configured four-octet value. -/
theorem word_spec (vals : Slice U8) (sp : server.config.Span) (hin : SpanIn vals sp)
    (h4 : sp.length.val = 4) :
    ∃ s w, server.config.octets vals sp = ok s ∧ server.budget.word s = ok w ∧
      ip w = Dhcp.word32 (spanOf vals.val sp) 0 := by
  obtain ⟨s, hs, hsv⟩ := octets_spec vals sp hin
  have hsl : s.val.length = 4 := by
    rw [hsv]; unfold SpanIn at hin; simp [spanList, List.length_take, List.length_drop]; omega
  obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec s 0#usize (by simp; omega)
  refine ⟨s, w, hs, ⟨hw, ?_⟩⟩
  have hwire : spanOf vals.val sp = DhcpDecode.wire s := by
    rw [DhcpDecode.wire, hsv]; rfl
  rw [hwire, DhcpDecode.word32_wire s 0 (by omega)]
  simp only [ip, hwv]
  rfl

/-- What `broadcast_legal` checks of `b`, against every configured mask. -/
def LegalB (c : server.config.Config) (b : Dhcp.IPv4) : Prop :=
  Dhcp.legalBroadcast none b = true ∧
  ∀ sp ∈ allSpans c 1#u8, Dhcp.legalBroadcast (some (Dhcp.word32 (spanOf c.values.val sp) 0)) b = true

/-- The configured value `j` of option `code`, read as the code reads it
(`nth_span`, `octets`, `word`): the word of its octets. -/
theorem nth_word (c : server.config.Config) (hc : CfgOk c) (code : U8)
    (hcode : code = 28#u8 ∨ code = 1#u8) (u : Usize) (hu : u.val < (allSpans c code).length)
    (sp : server.config.Span) (s : Slice U8) (w : U32)
    (hsp : server.budget.nth_span c code u = ok sp) (hs : server.config.octets c.values sp = ok s)
    (hw : server.budget.word s = ok w) :
    ip w = Dhcp.word32 (spanOf c.values.val ((allSpans c code)[u.val]'hu)) 0 := by
  rw [nth_span_spec c code u hu, ok.injEq] at hsp
  subst hsp
  have hpo := allSpans_ok c hc _ _ (List.getElem_mem hu)
  obtain ⟨s2, w2, hs2, hw2, hwv⟩ := word_spec c.values _ hpo.inside (span4 _ _ _ hpo hcode)
  rw [hs2, ok.injEq] at hs
  subst hs
  rw [hw2, ok.injEq] at hw
  subst hw
  exact hwv

/-- A row below a count the code computed, as an index. -/
theorem usize_below (n : Usize) (j : Nat) (hj : j < n.val) : ∃ u : Usize, u.val = j :=
  ⟨UScalar.ofNatCore j (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

theorem broadcast_legal_spec (c : server.config.Config) (hc : CfgOk c) (b : U32)
    (h : server.budget.broadcast_legal c b = ok true) : LegalB c (ip b) := by
  obtain ⟨h1, n, hn, hall⟩ := (DhcpServerBudget.broadcast_legal_true c b).1 h
  rw [DhcpOptionKind.legal_broadcast_spec, ok.injEq] at h1
  have hnv := count_all_spec c 1#u8 n hn
  refine ⟨h1, fun sp hsp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsp
  obtain ⟨u, rfl⟩ := usize_below n j (by omega)
  obtain ⟨sp', s, m, hsp', hs, hm, hl⟩ := hall u (by omega)
  rw [DhcpOptionKind.legal_broadcast_spec, ok.injEq] at hl
  rw [← nth_word c hc 1#u8 (Or.inr rfl) u hj sp' s m hsp' hs hm]
  exact hl

/-- What `fits` establishes of broadcast addresses. -/
theorem fits_bcast (c : server.config.Config) (hc : CfgOk c) :
    (∀ sp ∈ allSpans c 28#u8, LegalB c (Dhcp.word32 (spanOf c.values.val sp) 0)) ∧
    (codesHas c.recognized (oct 28#u8) = true →
      ∀ j (hj : j < c.pools.val.length),
        LegalB c (ip (c.pools.val[j].network ||| ~~~ c.pools.val[j].mask))) := by
  obtain ⟨-, hcb, hdb⟩ := (DhcpServerBudget.fits_true c).1 hc.fits
  refine ⟨fun sp hsp => ?_, fun hr j hj => ?_⟩
  · obtain ⟨n, hn, hall⟩ := (DhcpServerBudget.configured_broadcasts_legal_true c).1 hcb
    have hnv := count_all_spec c 28#u8 n hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsp
    obtain ⟨u, rfl⟩ := usize_below n j (by omega)
    obtain ⟨sp', s, w, hsp', hs, hw, hl⟩ := hall u (by omega)
    rw [← nth_word c hc 28#u8 (Or.inl rfl) u hj sp' s w hsp' hs hw]
    exact broadcast_legal_spec c hc w hl
  · obtain ⟨r, hr', hall⟩ := (DhcpServerBudget.default_broadcasts_legal_true c).1 hdb
    rw [codes_has_spec, ok.injEq, hr] at hr'
    exact broadcast_legal_spec c hc _ (hall hr'.symm j hj)

end DhcpServerBcast
