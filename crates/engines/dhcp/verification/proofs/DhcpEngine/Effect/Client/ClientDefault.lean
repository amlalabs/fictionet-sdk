import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.client_default
import DhcpEngine.Effect.Client.HostRequirement

/-! # `client_default`, the one place proofs read it

Form: Run + iff (`ClientDefaultRun`, `client_default_effect`), nine
outcomes.

The value a client uses for a code no server and no default gave: the
Host Requirements value (`host_requirement`) for option 36 on Ethernet, for
options 38 and 39 with TCP keepalives, and for every code outside 31, 32,
36, 38 and 39; router discovery on (option 31) and the address to solicit
routers at (option 32: all-routers with multicast, else the limited
broadcast) when the host discovers routers (RFC 1256); nothing when the host
lacks what the code is about. `client_default_effect` and the equations it
is read from are the only proofs that unfold `client_default`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The codes `client_default` answers itself, not through
`host_requirement` alone. -/
def hostAware (code : U8) : Prop :=
  code.val = 31 ∨ code.val = 32 ∨ code.val = 36 ∨ code.val = 38 ∨ code.val = 39

/-- A run of `client_default`, one constructor per outcome. -/
inductive ClientDefaultRun (host : HostContext) (code : U8) : Option Value → Prop
  | ethernet {o : Option Value} (code36 : code.val = 36) (on : host.ethernet = true)
      (requirement : host_requirement host code = ok o) : ClientDefaultRun host code o
  | ethernetOff (code36 : code.val = 36) (off : host.ethernet = false) :
      ClientDefaultRun host code none
  | keepalive {o : Option Value} (code38 : code.val = 38 ∨ code.val = 39)
      (on : host.tcp_keepalive = true) (requirement : host_requirement host code = ok o) :
      ClientDefaultRun host code o
  | keepaliveOff (code38 : code.val = 38 ∨ code.val = 39) (off : host.tcp_keepalive = false) :
      ClientDefaultRun host code none
  | routerFlag (code31 : code.val = 31) (on : host.router_discovery = true) :
      ClientDefaultRun host code (some (.Flag true))
  | routerOff (code31 : code.val = 31 ∨ code.val = 32) (off : host.router_discovery = false) :
      ClientDefaultRun host code none
  | solicitMulticast (code32 : code.val = 32) (on : host.router_discovery = true)
      (multicast : host.multicast = true) :
      ClientDefaultRun host code (some (.Addr (DhcpAddress.addr 3758096386#u32)))
  | solicitBroadcast (code32 : code.val = 32) (on : host.router_discovery = true)
      (multicast : host.multicast = false) :
      ClientDefaultRun host code (some (.Addr DhcpAddress.broadcast))
  | other {o : Option Value} (other : ¬ hostAware code)
      (requirement : host_requirement host code = ok o) : ClientDefaultRun host code o

theorem client_default_36 (host : HostContext) (code : U8) (h : code.val = 36) :
    client_default host code =
      if host.ethernet then host_requirement host code else ok none := by
  obtain rfl : code = 36#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  rfl

theorem client_default_38 (host : HostContext) (code : U8) (h : code.val = 38 ∨ code.val = 39) :
    client_default host code =
      if host.tcp_keepalive then host_requirement host code else ok none := by
  rcases h with h | h
  · obtain rfl : code = 38#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 39#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl

theorem client_default_31 (host : HostContext) (code : U8) (h : code.val = 31) :
    client_default host code =
      if host.router_discovery then ok (some (.Flag true)) else ok none := by
  obtain rfl : code = 31#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  rfl

/-- 224.0.0.2, the all-routers address. -/
theorem routers_eq : core.net.ip_addr.Ipv4Addr.new 224#u8 0#u8 0#u8 2#u8 =
    ok (DhcpAddress.addr 3758096386#u32) :=
  congrArg ok (DhcpAddress.eq_addr.mpr (by decide +kernel))

theorem client_default_32 (host : HostContext) (code : U8) (h : code.val = 32) :
    client_default host code =
      if host.router_discovery then
        (if host.multicast then ok (some (.Addr (DhcpAddress.addr 3758096386#u32)))
          else ok (some (.Addr DhcpAddress.broadcast)))
      else ok none := by
  obtain rfl : code = 32#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  change (if host.router_discovery then _ else _) = _
  simp only [routers_eq, DhcpAddress.broadcast_eq, bind_ok]

theorem client_default_other (host : HostContext) (code : U8) (h : ¬ hostAware code) :
    client_default host code = host_requirement host code := by
  unfold hostAware at h
  unfold client_default
  split
  all_goals first
    | rfl
    | (exfalso; exact h (by decide))

/-- The effect lemma of `client_default`. -/
theorem client_default_effect (host : HostContext) (code : U8) (o : Option Value) :
    client_default host code = ok o ↔ ClientDefaultRun host code o := by
  constructor
  · intro h
    by_cases ha : hostAware code
    · rcases ha with h31 | h32 | h36 | hk | hk
      · rw [client_default_31 host code h31] at h
        cases hr : host.router_discovery
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          cases ok_inj h
          exact .routerOff (Or.inl h31) hr
        · simp only [hr, ↓reduceIte] at h
          cases ok_inj h
          exact .routerFlag h31 hr
      · rw [client_default_32 host code h32] at h
        cases hr : host.router_discovery
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          cases ok_inj h
          exact .routerOff (Or.inr h32) hr
        · cases hm : host.multicast
          · simp only [hr, hm, Bool.false_eq_true, ↓reduceIte] at h
            cases ok_inj h
            exact .solicitBroadcast h32 hr hm
          · simp only [hr, hm, ↓reduceIte] at h
            cases ok_inj h
            exact .solicitMulticast h32 hr hm
      · rw [client_default_36 host code h36] at h
        cases he : host.ethernet
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
          cases ok_inj h
          exact .ethernetOff h36 he
        · simp only [he, ↓reduceIte] at h
          exact .ethernet h36 he h
      all_goals
        have hk' : code.val = 38 ∨ code.val = 39 := by omega
        rw [client_default_38 host code hk'] at h
        cases ht : host.tcp_keepalive
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
          cases ok_inj h
          exact .keepaliveOff hk' ht
        · simp only [ht, ↓reduceIte] at h
          exact .keepalive hk' ht h
    · rw [client_default_other host code ha] at h
      exact .other ha h
  · intro run
    cases run with
    | ethernet h36 he hr => simp only [client_default_36 host code h36, he, ↓reduceIte, hr]
    | ethernetOff h36 he => simp only [client_default_36 host code h36, he, Bool.false_eq_true, ↓reduceIte]
    | keepalive hk ht hr => simp only [client_default_38 host code hk, ht, ↓reduceIte, hr]
    | keepaliveOff hk ht => simp only [client_default_38 host code hk, ht, Bool.false_eq_true, ↓reduceIte]
    | routerFlag h31 hr => simp only [client_default_31 host code h31, hr, ↓reduceIte]
    | routerOff hk hr =>
      rcases hk with h31 | h32
      · simp only [client_default_31 host code h31, hr, Bool.false_eq_true, ↓reduceIte]
      · simp only [client_default_32 host code h32, hr, Bool.false_eq_true, ↓reduceIte]
    | solicitMulticast h32 hr hm =>
      simp only [client_default_32 host code h32, hr, hm, ↓reduceIte]
    | solicitBroadcast h32 hr hm =>
      simp only [client_default_32 host code h32, hr, hm, Bool.false_eq_true, ↓reduceIte]
    | other ha hr => rw [client_default_other host code ha]; exact hr

/-- `client_default` answers for every code. -/
theorem client_default_ok (h : HostContext) (code : U8) : ∃ o, client_default h code = ok o := by
  by_cases ha : hostAware code
  · rcases ha with h31 | h32 | h36 | hk | hk
    · rw [client_default_31 h code h31]; split <;> exact ⟨_, rfl⟩
    · rw [client_default_32 h code h32]; split <;> (try split) <;> exact ⟨_, rfl⟩
    · rw [client_default_36 h code h36]; split
      · exact host_requirement_ok h code
      · exact ⟨_, rfl⟩
    all_goals
      rw [client_default_38 h code (by omega)]
      split
      · exact host_requirement_ok h code
      · exact ⟨_, rfl⟩
  · rw [client_default_other h code ha]; exact host_requirement_ok h code

end DhcpEffect
