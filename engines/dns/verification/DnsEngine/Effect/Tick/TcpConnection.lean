import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L3Loop

/-! # `Dns::tcp_connection`, the one place proofs read it

`tcp_connection remote id` answers the key of the first open client
connection to `remote` (`ClientTo`'s test) whose route is `fresh` for the
query ID `id`, or `none`. `tcp_connection_effect` states a run as
`TcpConnectionRun`; this file is the only proof that unfolds
`tick.Dns.tcp_connection` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- Connection `j` is passed over: past the connection array, not a client
connection to `remote`, or its route is not fresh for `id`. -/
inductive TcpConnectionSkip (s : Dns L S A C Q P X) (remote : Endpoint) (id : U16) (j : Usize) :
    Prop
  | far (past : ¬ j.val < C.val)
  | other {c : Connection} (read : Array.index_usize s.connections j = ok c)
      (test : table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test remote c =
        ok false)
  | stale {c : Connection} (read : Array.index_usize s.connections j = ok c)
      (test : table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test remote c =
        ok true)
      (fresh : tick.Dns.fresh s (.Tcp c.key) id = ok false)

/-- Connection `j` is taken. -/
private inductive TcpConnectionHit (s : Dns L S A C Q P X) (remote : Endpoint) (id : U16) :
    Usize → Option U64 → Prop
  | mk {j : Usize} {c : Connection} (read : Array.index_usize s.connections j = ok c)
      (test : table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test remote c =
        ok true)
      (fresh : tick.Dns.fresh s (.Tcp c.key) id = ok true) :
      TcpConnectionHit s remote id j (some c.key)

/-- What a run of `tcp_connection` answered. -/
inductive TcpConnectionRun (s : Dns L S A C Q P X) (remote : Endpoint) (id : U16) :
    Option U64 → Prop
  /-- Connection `i` is the first client connection to `remote` that is fresh. -/
  | found {i : Usize} {c : Connection} (below : i.val < s.connection_count.val)
      (read : Array.index_usize s.connections i = ok c)
      (test : table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test remote c =
        ok true)
      (fresh : tick.Dns.fresh s (.Tcp c.key) id = ok true)
      (before : ∀ j : Usize, j.val < i.val → TcpConnectionSkip s remote id j) :
      TcpConnectionRun s remote id (some c.key)
  /-- Every connection is passed over. -/
  | none (all : ∀ j : Usize, j.val < s.connection_count.val → TcpConnectionSkip s remote id j) :
      TcpConnectionRun s remote id none

private theorem tcp_connection_loop_iff (s : Dns L S A C Q P X) (remote : Endpoint) (id : U16)
    (start : Usize) (r : Option U64) :
    tick.Dns.tcp_connection_loop s id remote start = ok r ↔
      LoopFirst s.connection_count (TcpConnectionSkip s remote id) (TcpConnectionHit s remote id)
        none start r := by
  apply loopSearch_iff (fun i => tick.Dns.tcp_connection_loop s id remote i)
  · intro i r hge
    have hn : ¬ i < s.connection_count := by scalar_tac
    conv_lhs => unfold tick.Dns.tcp_connection_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < s.connection_count := by scalar_tac
    conv_lhs => unfold tick.Dns.tcp_connection_loop
    simp only [hl, ↓reduceIte]
    by_cases hC : i < C
    · obtain ⟨c, hc⟩ := loopIndex_ok s.connections i (by scalar_tac)
      simp only [hC, ↓reduceIte, hc, bind_ok]
      constructor
      · intro h
        obtain ⟨b, hb, h⟩ := bind_ok_inv h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            rw [← ok_inj h]
            exact Or.inl (.mk hc hb hb1)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
            exact Or.inr ⟨.stale hc hb hb1, h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
          exact Or.inr ⟨.other hc hb, h⟩
      · rintro (hit | ⟨sk, h⟩)
        · cases hit with
          | mk read test fresh =>
            rw [hc] at read; cases ok_inj read
            simp only [test, bind_ok, ↓reduceIte, fresh]
        · cases sk with
          | far past => exact absurd (by scalar_tac) past
          | other read test =>
            rw [hc] at read; cases ok_inj read
            simp only [test, bind_ok, Bool.false_eq_true, ↓reduceIte, inc]
            exact h
          | stale read test fresh =>
            rw [hc] at read; cases ok_inj read
            simp only [test, bind_ok, ↓reduceIte, fresh, Bool.false_eq_true, inc]
            exact h
    · simp only [hC, ↓reduceIte, inc, bind_ok]
      constructor
      · intro h; exact Or.inr ⟨.far (by scalar_tac), h⟩
      · rintro (hit | ⟨-, h⟩)
        · cases hit with
          | mk read => exact absurd (by have := loopIndex_lt read; scalar_tac) hC
        · exact h

/-- The effect lemma of `Dns::tcp_connection`. -/
theorem tcp_connection_effect (s : Dns L S A C Q P X) (remote : Endpoint) (id : U16)
    (r : Option U64) :
    tick.Dns.tcp_connection s remote id = ok r ↔ TcpConnectionRun s remote id r := by
  unfold tick.Dns.tcp_connection
  rw [tcp_connection_loop_iff]
  constructor
  · intro h
    cases h with
    | hit _ below before hit =>
      cases hit with
      | mk read test fresh =>
        exact .found below read test fresh (fun j hj => before j (Nat.zero_le _) hj)
    | none all => exact .none (fun j hj => all j (Nat.zero_le _) hj)
  · intro run
    cases run with
    | found below read test fresh before =>
      exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk read test fresh)
    | none all => exact .none (fun j _ hj => all j hj)

end DnsEffect.Tick
