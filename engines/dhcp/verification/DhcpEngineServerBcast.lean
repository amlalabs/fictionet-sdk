import DhcpEngineServerFit

/-! # What `budget`'s broadcast checks establish (`engines/dhcp/src/server/budget.rs`)

`configured_broadcasts_legal` and `default_broadcasts_legal` test every
broadcast address the configuration can put in a reply (option 28: every
configured value, and each pool's subnet broadcast when the server
recognizes the code) against every subnet mask it can put beside it
(option 1: every configured value), with `legal_broadcast` (RFC 2132
section 5.3, RFC 1122 section 3.2.1.3). `nth_span` reads the configured
values of a code across the tables in order (`allSpans`); `count_all`
counts them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerParams DhcpServerHostReq DhcpServerBudget

namespace DhcpServerBcast

/-- The configured values of `code` across the tables, in table order. -/
def allSpans (c : server.config.Config) (code : U8) : List server.config.Span :=
  (c.explicit.val.filter (fun r => r.code == code)).map (·.value) ++
  ((c.clients.val.filter (fun r => r.code == code)).map (·.value) ++
  ((c.classes.val.filter (fun r => r.code == code)).map (·.value) ++
  (c.subnets.val.filter (fun r => r.code == code)).map (·.value)))

theorem count_explicit_spec (s : Slice server.config.Param) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_explicit_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_explicit_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_explicit_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem count_clients_spec (s : Slice server.config.ClientParam) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_clients_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_clients_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_clients_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem count_classes_spec (s : Slice server.config.ClassParam) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_classes_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_classes_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_classes_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem count_subnets_spec (s : Slice server.config.SubnetParam) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_subnets_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_subnets_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_subnets_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem nth_explicit_spec (c : server.config.Config) (code : U8) :
    ∀ n (k j : Usize), c.explicit.val.length - j.val = n → j.val ≤ c.explicit.val.length →
      (∀ r, ((c.explicit.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j = ok r.value) ∧
      (((c.explicit.val.drop j.val).filter (fun r => r.code == code)).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - ((c.explicit.val.drop j.val).filter
            (fun r => r.code == code)).length ∧
          server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k j = server.budget.nth_client_span { c with } code k') := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle
    have hd : c.explicit.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨fun r hr => by simp at hr, fun _ => ⟨k, by simp, ?_⟩⟩
    rw [server.budget.nth_span_loop]
    simp only [not_lt_len j c.explicit (by omega), ↓reduceIte]
  | succ n ih =>
    intro k j hn hle
    have hj : j.val < c.explicit.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j c.explicit.val.length hj (slice_max c.explicit)
    have e1 : c.explicit.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ c.explicit.val.length := by rw [hj1v]; omega
    have ih' := ih k j1 e1 e2
    rw [hj1v] at ih'
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    by_cases hc : c.explicit.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        refine ⟨fun r hr => ?_, fun h => by omega⟩
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [server.budget.nth_span_loop]
        simp only [lt_len j c.explicit hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        have ih1 := ih k1 j1 e1 e2
        rw [hj1v, hk1'] at ih1
        have hrun : server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k j =
            server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k1 j1 := by
          rw [server.budget.nth_span_loop]
          simp only [lt_len j c.explicit hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk,
            hk1, hj1]
        rw [hrun]
        refine ⟨fun r hr => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hr
          simp only [hk0, ↓reduceIte] at hr
          exact hr
        · obtain ⟨k', hk', hrun'⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun'⟩
    · have hf : (c.explicit.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrun : server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j =
          server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j1 := by
        rw [server.budget.nth_span_loop]
        simp only [lt_len j c.explicit hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hj1]
      rw [hrun]
      exact ih'

theorem nth_clients_spec (c : server.config.Config) (code : U8) :
    ∀ n (k j : Usize), c.clients.val.length - j.val = n → j.val ≤ c.clients.val.length →
      (∀ r, ((c.clients.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j = ok r.value) ∧
      (((c.clients.val.drop j.val).filter (fun r => r.code == code)).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - ((c.clients.val.drop j.val).filter
            (fun r => r.code == code)).length ∧
          server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k j = server.budget.nth_class_span { c with } code k') := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle
    have hd : c.clients.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨fun r hr => by simp at hr, fun _ => ⟨k, by simp, ?_⟩⟩
    rw [server.budget.nth_client_span_loop]
    simp only [not_lt_len j c.clients (by omega), ↓reduceIte]
  | succ n ih =>
    intro k j hn hle
    have hj : j.val < c.clients.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j c.clients.val.length hj (slice_max c.clients)
    have e1 : c.clients.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ c.clients.val.length := by rw [hj1v]; omega
    have ih' := ih k j1 e1 e2
    rw [hj1v] at ih'
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    by_cases hc : c.clients.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        refine ⟨fun r hr => ?_, fun h => by omega⟩
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [server.budget.nth_client_span_loop]
        simp only [lt_len j c.clients hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        have ih1 := ih k1 j1 e1 e2
        rw [hj1v, hk1'] at ih1
        have hrun : server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k j =
            server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k1 j1 := by
          rw [server.budget.nth_client_span_loop]
          simp only [lt_len j c.clients hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk,
            hk1, hj1]
        rw [hrun]
        refine ⟨fun r hr => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hr
          simp only [hk0, ↓reduceIte] at hr
          exact hr
        · obtain ⟨k', hk', hrun'⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun'⟩
    · have hf : (c.clients.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrun : server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j =
          server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j1 := by
        rw [server.budget.nth_client_span_loop]
        simp only [lt_len j c.clients hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hj1]
      rw [hrun]
      exact ih'

theorem nth_classes_spec (c : server.config.Config) (code : U8) :
    ∀ n (k j : Usize), c.classes.val.length - j.val = n → j.val ≤ c.classes.val.length →
      (∀ r, ((c.classes.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j = ok r.value) ∧
      (((c.classes.val.drop j.val).filter (fun r => r.code == code)).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - ((c.classes.val.drop j.val).filter
            (fun r => r.code == code)).length ∧
          server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k j = server.budget.nth_subnet_span { c with } code k') := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle
    have hd : c.classes.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨fun r hr => by simp at hr, fun _ => ⟨k, by simp, ?_⟩⟩
    rw [server.budget.nth_class_span_loop]
    simp only [not_lt_len j c.classes (by omega), ↓reduceIte]
  | succ n ih =>
    intro k j hn hle
    have hj : j.val < c.classes.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j c.classes.val.length hj (slice_max c.classes)
    have e1 : c.classes.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ c.classes.val.length := by rw [hj1v]; omega
    have ih' := ih k j1 e1 e2
    rw [hj1v] at ih'
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    by_cases hc : c.classes.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        refine ⟨fun r hr => ?_, fun h => by omega⟩
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [server.budget.nth_class_span_loop]
        simp only [lt_len j c.classes hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        have ih1 := ih k1 j1 e1 e2
        rw [hj1v, hk1'] at ih1
        have hrun : server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k j =
            server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max code k1 j1 := by
          rw [server.budget.nth_class_span_loop]
          simp only [lt_len j c.classes hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk,
            hk1, hj1]
        rw [hrun]
        refine ⟨fun r hr => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hr
          simp only [hk0, ↓reduceIte] at hr
          exact hr
        · obtain ⟨k', hk', hrun'⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun'⟩
    · have hf : (c.classes.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrun : server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j =
          server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max code k j1 := by
        rw [server.budget.nth_class_span_loop]
        simp only [lt_len j c.classes hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hj1]
      rw [hrun]
      exact ih'

end DhcpServerBcast
