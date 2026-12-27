import DhcpEngine.Lemmas.Server.Params
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Budget.ControlBytes
import DhcpEngine.Effect.Server.Budget.ExplicitLongest
import DhcpEngine.Effect.Server.Budget.ClientsLongest
import DhcpEngine.Effect.Server.Budget.ClassesLongest
import DhcpEngine.Effect.Server.Budget.SubnetsLongest
import DhcpEngine.Effect.Server.Budget.DefaultLongest
import DhcpEngine.Effect.Server.Budget.CodeCost
import DhcpEngine.Effect.Server.Budget.SizesFit

/-! # What `budget::sizes_fit` establishes (`crates/engines/dhcp/src/server/budget.rs`)

`sizes_fit` sums, over the codes 1 to 254, the octets the longest value
any rule can select for the code takes in a reply (`costOf`: the longest
configured value of the code in any table, the pool's mask for option 1, or its
Host Requirements default, plus its code and length octets), and checks that with the
control options and the longest client identifier it fits 548 octets.
`sizes_spec` reads the check back. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerParams DhcpServerHostReq

namespace DhcpServerBudget

/-- The length of the Host Requirements default of a code other than 28,
as one more than its length (0 when there is none). -/
def hrLongest (c : server.config.Config) (code : U8) : Nat :=
  ((DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val).map
    (fun v => v.bytes.length + 1)).getD 0

/-- `default_longest`. -/
def defLongest (c : server.config.Config) (code : U8) : Nat :=
  if codesHas c.recognized (oct code) then
    (if code = 28#u8 then 5 else hrLongest c code)
  else 0

theorem default_longest_spec (c : server.config.Config) (hc : CfgOk c) (code : U8) :
    ∃ x, server.budget.default_longest c code = ok x ∧ x.val = defLongest c code := by
  have hhas := codes_has_spec c.recognized code
  unfold defLongest
  cases hb : codesHas c.recognized (oct code) with
  | false =>
    exact ⟨_, (default_longest_effect c code _).2 (.unrecognized (by rw [hhas, hb])), rfl⟩
  | true =>
    simp only [↓reduceIte]
    by_cases h28 : code = 28#u8
    · have hrun := (default_longest_effect c code _).2 (.broadcast (by rw [hhas, hb]) h28)
      simp only [h28, ↓reduceIte]
      subst h28
      exact ⟨_, hrun, rfl⟩
    · simp only [h28, ↓reduceIte]
      obtain ⟨len, a, hl, ⟨hl4, hlv⟩⟩ := host_req_bytes_spec c.host hc.keepalive code
      unfold hrLongest
      by_cases h0 : len = 0#usize
      · subst h0
        simp only [show (0#usize : Usize).val = 0 from rfl, ↓reduceIte] at hlv
        have hn : DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val = none := by
          cases hh : DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val <;> simp_all
        rw [hn]
        exact ⟨_, (default_longest_effect c code _).2 (.absent (by rw [hhas, hb]) h28 a hl), rfl⟩
      · have h0' : len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [ite_eq_right h0'] at hlv
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := len) (y := 1#usize) (by
          have := DhcpEncode.usize_max_ge_2_32; simp; omega))
        have ha : a.val.length = 4 := by simp
        refine ⟨x, (default_longest_effect c code x).2 (.present (by rw [hhas, hb]) h28 len a hl h0
          x hx), ?_⟩
        cases hh : DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val with
        | none => rw [hh] at hlv; simp at hlv
        | some v =>
          rw [hh] at hlv
          simp only [Option.map_some, Option.some.injEq] at hlv
          rw [hxv, Option.map_some, Option.getD_some, ← hlv]
          simp [octs, List.length_take, ha]
          omega

/-- `code_cost`. -/
def costOf (c : server.config.Config) (code : U8) : Nat :=
  let best := max (max (max (max
    (longestOf c.explicit.val code (·.code) (·.value.length.val) 0)
    (longestOf c.clients.val code (·.code) (·.value.length.val) 0))
    (longestOf c.classes.val code (·.code) (·.value.length.val) 0))
    (longestOf c.subnets.val code (·.code) (·.value.length.val) (if code = 1#u8 then 5 else 0)))
    (defLongest c code)
  if best = 0 then 0 else best + 1

theorem hrLongest_le (c : server.config.Config) (code : U8) : hrLongest c code ≤ 5 := by
  unfold hrLongest DhcpHostDefaults.hostRequirement
  split <;> simp [DhcpHostDefaults.Value.bytes, DhcpHostDefaults.wordBytes]

theorem defLongest_le (c : server.config.Config) (code : U8) : defLongest c code ≤ 5 := by
  unfold defLongest
  have := hrLongest_le c code
  split
  · split <;> omega
  · omega

theorem costOf_le (c : server.config.Config) (hc : CfgOk c) (code : U8) : costOf c code ≤ 257 := by
  unfold costOf
  have h1 := longestOf_le c.explicit.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.explicit r hr).len) (by omega)
  have h2 := longestOf_le c.clients.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.clients r hr).param.len) (by omega)
  have h3 := longestOf_le c.classes.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.classes r hr).param.len) (by omega)
  have h4 := longestOf_le c.subnets.val code (·.code) (·.value.length.val) (if code = 1#u8 then 5 else 0)
    (fun r hr => (hc.subnets r hr).param.len) (by split <;> omega)
  have h5 := defLongest_le c code
  dsimp only
  split_ifs at h4 ⊢ <;> omega

theorem code_cost_spec (c : server.config.Config) (hc : CfgOk c) (code : U8) :
    ∃ x, server.budget.code_cost c code = ok x ∧ x.val = costOf c code := by
  obtain ⟨e, he, hev⟩ := explicit_longest_eq c code (fun r hr => (hc.explicit r hr).len)
  obtain ⟨cl, hcl, hclv⟩ := clients_longest_eq c code (fun r hr => (hc.clients r hr).param.len)
  obtain ⟨cs, hcs, hcsv⟩ := classes_longest_eq c code (fun r hr => (hc.classes r hr).param.len)
  obtain ⟨sn, hsn, hsnv⟩ := subnets_longest_eq c code (fun r hr => (hc.subnets r hr).param.len)
  obtain ⟨d, hd, hdv⟩ := default_longest_spec c hc code
  have h1 : e.val ≤ 256 := by
    rw [hev]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.explicit r hr).len) (by omega)
  have h2 : cl.val ≤ 256 := by
    rw [hclv]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.clients r hr).param.len) (by omega)
  have h3 : cs.val ≤ 256 := by
    rw [hcsv]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.classes r hr).param.len) (by omega)
  have h4 : sn.val ≤ 256 := by
    rw [hsnv]; exact longestOf_le _ _ _ _ _ (fun r hr => (hc.subnets r hr).param.len)
      (by split <;> omega)
  have h5 : d.val ≤ 256 := by rw [hdv]; have := defLongest_le c code; omega
  obtain ⟨x, hx, hxv⟩ := code_cost_eq c code e cl cs sn d he hcl hcs hsn hd h1 h2 h3 h4 h5
  refine ⟨x, hx, ?_⟩
  rw [hxv, hev, hclv, hcsv, hsnv, hdv]
  rfl

/-- The costs of the codes from `lo` to 254. -/
def sumCost (c : server.config.Config) (lo : Nat) : Nat :=
  ((List.range' lo (255 - lo)).map (fun n => costOf c (u8of n))).sum

theorem sumCost_step (c : server.config.Config) (lo : Nat) (h : lo < 255) :
    sumCost c lo = costOf c (u8of lo) + sumCost c (lo + 1) := by
  unfold sumCost
  have : 255 - lo = (255 - (lo + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.map_cons, List.sum_cons]

/-- `sizes_fit`: the worst case fits 548 octets. -/
theorem sizes_spec (c : server.config.Config) (hc : CfgOk c)
    (h : server.budget.sizes_fit c = ok true) :
    275 + c.client_id_bytes_max.val + sumCost c 1 ≤ 548 := by
  rw [sizes_fit_eq c (fun n => costOf c (u8of n))
    (fun code => by
      obtain ⟨x, hx, hxv⟩ := code_cost_spec c hc code
      have hu : u8of code.val = code := UScalar.eq_of_val_eq (by
        rw [u8of_val]
        have : code.val < 256 := by scalar_tac
        omega)
      exact ⟨x, hx, by rw [hxv, hu]⟩)
    (fun n _ => by have := costOf_le c hc (u8of n); omega) hc.idmax] at h
  exact of_decide_eq_true (DhcpServerEffect.ok_inj h)

end DhcpServerBudget
