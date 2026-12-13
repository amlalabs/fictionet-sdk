import FictionetLayerTcp

/-! # Calls of the general path that do not read the cookie MTU stash

`take_cookie_ack` puts the device MTU in `cookie_ack_mtu` around its call to
`take`; only `confirm_cookie` reads it. The lookups and guards the general
path makes answer the same on the host with the stash (`stash m s`) as
without it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type}

/-- The host with `m` in `cookie_ack_mtu`. -/
abbrev stash (m : U32) (s : Tcp M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow :=
  { s with cookie_ack_mtu := m }

section
variable (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (m : U32)

theorem find_for_stash (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem (stash m s) net sp dp = Tcp.find_for mem s net sp dp := rfl

theorem row_would_owe_reset_stash (at_ : Usize) (sg : arrive.Seg) :
    Tcp.row_would_owe_reset mem (stash m s) at_ sg = Tcp.row_would_owe_reset mem s at_ sg := rfl

theorem syn_would_owe_reset_stash (at_ : Usize) (sg : arrive.Seg) (mss : Option U16)
    (net : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    Tcp.syn_would_owe_reset mem (stash m s) at_ sg mss net mtu =
      Tcp.syn_would_owe_reset mem s at_ sg mss net mtu := rfl

theorem time_wait_handoff_stash (at_ : Usize) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (sg : arrive.Seg) (mss : Option U16) (mtu : U32) :
    Tcp.time_wait_handoff mem (stash m s) at_ net sp dp sg mss mtu =
      Tcp.time_wait_handoff mem s at_ net sp dp sg mss mtu := rfl

theorem persistent_listener_slot_stash (net : fictionet_proto_tcp.segment.Network) (dp : U16) :
    Tcp.persistent_listener_slot mem (stash m s) net dp = Tcp.persistent_listener_slot mem s net dp :=
  rfl

theorem cookie_of_stash (ends : conn.Ends) (sg : arrive.Seg) (now : U64) :
    cookie.Tcp.cookie_of mem (stash m s) ends sg now = cookie.Tcp.cookie_of mem s ends sg now := rfl

theorem step_clock_stash (now : U64) :
    Tcp.step_clock mem (stash m s) now =
      (do let (e, t) ← Tcp.step_clock mem s now; ok (e, stash m t)) := by
  unfold Tcp.step_clock
  cases seq.clock_at now <;> simp only [bind_ok, bind_fail, bind_div] <;> split <;> rfl

end

end TcpLayerCookieStash
