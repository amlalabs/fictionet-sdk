import NetProofs.Lemmas.Configured.InitialFields
import StackProofs.Lemmas.StackMemory

/-! # The stack as `net` configures it at the start: the names

`net` builds its stack with `Stack::new` at time 0 (`NetTopCore.netStackNew`)
and then calls `Stack::configure` once with its IPv4 and IPv6 addresses and
default gateways, no static route. After that call IP holds the addresses
in its own tables (`held4`, `held6`): every IPv4 address `Host::add4`
took, and on a bare IP link of MTU at least 1280 every IPv6 address the
link assigned at once (on Ethernet the addresses are tentative, so none).
The link holds the directed broadcasts of the IPv4 addresses IP took
(`Directed`), at most four. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- The IPv4 addresses IP holds, in order. -/
def held4 {R MB : Usize} (st : Stack R MB) : List fictionet_layer_ip.Cidr4 :=
  st.ip.host.v4.val.take st.ip.host.v4_len.val

/-- The IPv6 addresses IP holds, in order. -/
def held6 {R MB : Usize} (st : Stack R MB) : List fictionet_layer_ip.Cidr6 :=
  st.ip.host.v6.val.take st.ip.host.v6_len.val

/-- IP's configuration as `net` builds it: `Config::new(mtu)` with the
loopback flag and the two default gateways. -/
def stackIpConfigWith (mtu : Usize) (loopback : Bool) (gateway4 : U32) (gateway6 : U128) :
    fictionet_layer_ip.Config :=
  { NetTopCore.stackIpConfig mtu loopback with gateway4 := gateway4, gateway6 := gateway6 }

/-- `bs` are the directed broadcasts of the IPv4 addresses `cs`, in order:
`address | !mask` of each address whose prefix is shorter than /31
(`Stack::configure`, RFC 919, RFC 922). -/
inductive Directed : List fictionet_layer_ip.Cidr4 → List U32 → Prop
  | nil : Directed [] []
  | short {c : fictionet_layer_ip.Cidr4} {cs : List fictionet_layer_ip.Cidr4} {bs : List U32} {m : U32}
      (prefixShort : c.prefix.val < 31) (mask : fictionet_layer_ip.mask4 c.prefix = ok m)
      (rest : Directed cs bs) :
      Directed (c :: cs) ((c.address ||| ~~~m) :: bs)
  | long {c : fictionet_layer_ip.Cidr4} {cs : List fictionet_layer_ip.Cidr4} {bs : List U32}
      (prefixLong : 31 ≤ c.prefix.val) (rest : Directed cs bs) :
      Directed (c :: cs) bs

/-- The IP host as the stack holds it. -/
abbrev StackHost (R MB : Usize) := fictionet_layer_ip.Host (IpArena R MB)
  (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
  (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
  (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
  (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB)
  (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- `Host::add4` on each address of `cs` in turn, from `h` to `h'`;
`taken` are the addresses it took (answered `true`), in order. -/
inductive Took {R MB : Usize} : StackHost R MB → List fictionet_layer_ip.Cidr4 → StackHost R MB → List fictionet_layer_ip.Cidr4 → Prop
  | nil {h : StackHost R MB} : Took h [] h []
  | took {h h1 h' : StackHost R MB} {c : fictionet_layer_ip.Cidr4} {cs taken : List fictionet_layer_ip.Cidr4}
      (add : fictionet_layer_ip.Host.add4 (StackEffect.stackMem R MB) h c = ok (true, h1))
      (rest : Took h1 cs h' taken) :
      Took h (c :: cs) h' (c :: taken)
  | refused {h h1 h' : StackHost R MB} {c : fictionet_layer_ip.Cidr4} {cs taken : List fictionet_layer_ip.Cidr4}
      (add : fictionet_layer_ip.Host.add4 (StackEffect.stackMem R MB) h c = ok (false, h1))
      (rest : Took h1 cs h' taken) :
      Took h (c :: cs) h' taken

/-- `Took` is a function of where it starts and what it adds. -/
theorem Took.unique {R MB : Usize} {h : StackHost R MB} {cs : List fictionet_layer_ip.Cidr4} {h₁ h₂ : StackHost R MB}
    {t₁ t₂ : List fictionet_layer_ip.Cidr4} (one : Took h cs h₁ t₁) (two : Took h cs h₂ t₂) :
    h₁ = h₂ ∧ t₁ = t₂ := by
  induction one generalizing h₂ t₂ with
  | nil => cases two; exact ⟨rfl, rfl⟩
  | took add rest ih =>
    cases two with
    | took add' rest' =>
      rw [add] at add'
      cases Result.ok_injective add'
      obtain ⟨rfl, rfl⟩ := ih rest'
      exact ⟨rfl, rfl⟩
    | refused add' rest' =>
      rw [add] at add'
      cases Result.ok_injective add'
  | refused add rest ih =>
    cases two with
    | took add' rest' =>
      rw [add] at add'
      cases Result.ok_injective add'
    | refused add' rest' =>
      rw [add] at add'
      cases Result.ok_injective add'
      exact ih rest'

end NetConfigured
