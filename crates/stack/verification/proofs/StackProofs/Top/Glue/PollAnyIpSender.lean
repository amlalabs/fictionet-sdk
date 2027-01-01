import StackProofs.Top.Glue.PollAnyIpSender4
import StackProofs.Top.Glue.PollEntryIpConfiguredState

/-! The host for one send, with `any_ip` on or off: `sendHost` is the configured host, and beside
its own addresses the source of the request when the host only takes that in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host sends from the IPv6 address `src` at the clock `clock`, and only takes it in. -/
def takenSender6 (c : Config) (e6 : Addresses6) (r6 : List routes.Route6) (clock : U64) (src : U128) : Bool :=
  (c.any_ip && unicastSource6 src && !(e6.duplicates.any fun d => decide (d = src)) &&
      (selectRoute6 r6 src clock).any fun router => e6.held.any fun cidr => decide (cidr.address = router)) &&
    !(e6.held.any fun cidr => decide (cidr.address = src))

/-- The source of the request `rq` as an address taken in: none when the host holds it or does
not send from it. -/
def senderOf (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (clock : U64) (rq : IpSend U32 Unit) : TakenAddress :=
  match rq.source, rq.destination with
  | .V4 s, .V4 d => senderAddress4 c e4 r4 clock (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d)
  | .V6 s, .V6 _ =>
    if takenSender6 c e6 r6 clock (core.num.U128.from_be_bytes s) then
      { v6 := some (core.num.U128.from_be_bytes s) } else {}
  | _, _ => {}

/-- The configured host, with the source of the request `rq` among its own when it only takes
that in. -/
def sendHost (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (clock : U64) (rq : IpSend U32 Unit) : HostConfig :=
  hostConfigTaking (hostOf c e4 e6 g4 g6) (senderOf c e4 e6 r4 r6 clock rq)

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {clock : U64} {rq : IpSend U32 Unit}

theorem senderOf_v4 {s d : Std.Array U8 4#usize} (source : rq.source = .V4 s) (destination : rq.destination = .V4 d) :
    senderOf c e4 e6 r4 r6 clock rq =
      senderAddress4 c e4 r4 clock (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) := by
  simp [senderOf, source, destination]

theorem senderOf_v6 {s d : Std.Array U8 16#usize} (source : rq.source = .V6 s) (destination : rq.destination = .V6 d) :
    senderOf c e4 e6 r4 r6 clock rq =
      if takenSender6 c e6 r6 clock (core.num.U128.from_be_bytes s) then
        { v6 := some (core.num.U128.from_be_bytes s) } else {} := by
  simp [senderOf, source, destination]

/-- Without an IPv4 static route no IPv4 source is only taken in. -/
theorem senderOf_nil4 {d : Std.Array U8 4#usize} (destination : rq.destination = .V4 d) :
    senderOf c e4 e6 [] r6 clock rq = {} := by
  cases source : rq.source with
  | V4 s => rw [senderOf_v4 source destination, senderAddress4_of_no takenSender4_nil]
  | V6 s => simp [senderOf, source, destination]

/-- Without an IPv6 static route no IPv6 source is only taken in. -/
theorem senderOf_nil6 {d : Std.Array U8 16#usize} (destination : rq.destination = .V6 d) :
    senderOf c e4 e6 r4 [] clock rq = {} := by
  cases source : rq.source with
  | V4 s => simp [senderOf, source, destination]
  | V6 s => simp [senderOf_v6 source destination, takenSender6, selectRoute6_nil]

theorem sendHost_of_none (none_ : senderOf c e4 e6 r4 r6 clock rq = {}) :
    sendHost c e4 e6 g4 g6 r4 r6 clock rq = hostOf c e4 e6 g4 g6 := by
  rw [sendHost, none_, hostConfigTaking_none]

/-- With the setting off nothing is taken in. -/
theorem sendHost_of_off (off : c.any_ip = false) :
    sendHost c e4 e6 g4 g6 r4 r6 clock rq = hostOf c e4 e6 g4 g6 := by
  refine sendHost_of_none ?_
  unfold senderOf
  split
  · exact senderAddress4_of_no (by simp [takenSender4, off])
  · simp [takenSender6, off]
  · rfl

/-- The sender is an address the step may count as the host's own. -/
theorem senderOf_taking {c₀ : Config} {st : IpEvolvedState}
    (anyIp : st.anyIp = c.any_ip) (addresses : st.addrs4 = e4) (rows4 : st.tried4 = r4) (rows6 : st.tried6 = r6)
    (held : st.q.six.held = e6.held.map cidr6Of)
    (dups : ∀ a : U128, (st.q.six.configured.any fun e => decide (e.cidr.1 = natBytes 16 a.val) && e.duplicate) =
      e6.duplicates.any fun d => decide (d = a))
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) :
    st.Taking c₀ clock (senderOf c e4 e6 r4 r6 clock rq) none := by
  have nothing : st.Taking c₀ clock {} none :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  unfold senderOf
  split
  · exact senderAddress4_taking anyIp addresses rows4 host
  · rename_i s _ _ _
    cases is : takenSender6 c e6 r6 clock (core.num.U128.from_be_bytes s) with
    | false => simpa using nothing
    | true =>
      refine ⟨(fun _ h => by simp at h), fun address named => ?_, (fun _ _ h => nomatch h)⟩
      simp only [↓reduceIte, Option.some.injEq] at named
      subst named
      set src := core.num.U128.from_be_bytes s
      simp only [takenSender6, Bool.and_eq_true, Bool.not_eq_true'] at is
      obtain ⟨⟨⟨⟨on, unicast⟩, notDup⟩, routed⟩, notHeld⟩ := is
      have fits (a : U128) : a.val < 256 ^ 16 := by have := u128_lt a; norm_num at *; omega
      have names (router : U128) : (st.q.six.held.any fun held => held.1 == natBytes 16 router.val) =
          e6.held.any fun cidr => decide (cidr.address = router) := by
        rw [held, List.any_map]
        congr 1
        funext cidr
        have key : natBytes 16 cidr.address.val = natBytes 16 router.val ↔ cidr.address = router :=
          ⟨fun h => UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits _) (fits _) h), fun h => by rw [h]⟩
        show (natBytes 16 cidr.address.val == natBytes 16 router.val) = decide (cidr.address = router)
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact key
      refine ⟨?_, ?_⟩
      · unfold IpEvolvedState.takes6
        simp only [names, dups src]
        rw [anyIp, rows6, on, unicast, notDup, routed]
        rfl
      · rw [host, hostOf_own6, List.any_eq_false]
        intro cidr inside same
        rw [beq_iff_eq] at same
        exact List.any_eq_false.mp notHeld cidr inside
          (decide_eq_true (UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits _) (fits _) same)).symm)
  · exact nothing

#print axioms senderOf_taking

end StackGlue.Poll
