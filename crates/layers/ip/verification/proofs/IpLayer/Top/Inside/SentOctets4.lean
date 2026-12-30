import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.SpecFields.ProtoFrag
import IpLayer.Top.Inside.NotOwed

/-! # A TCP packet that the host sends itself holds what a transport asked for

It is of a SEND, for none of the messages of IP is one of TCP (`tcp_not_owed`). Its source and its protocol are those of the
request, and each octet of its data stands in the data of the request where the packet says, whole or a fragment
(`tcp_inside_octets`). -/

open Aeneas.Std
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- An octet of one part, in all of them joined. -/
private theorem joined_byte {l : List (List UInt8)} {part : List UInt8} {b : UInt8} : ∀ {i j : Nat}, l[i]? = some part →
    part[j]? = some b → (l.foldr (· ++ ·) [])[((l.take i).map List.length).foldl (· + ·) 0 + j]? = some b := by
  simp only [← List.sum_eq_foldl]
  induction l with
  | nil => intro _ _ no; cases no
  | cons first rest ih =>
    intro i j here at_
    cases i with
    | zero => cases here; simpa using (List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1).trans at_
    | succ i =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.foldr_cons,
        List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
      exact ih here at_

/-- Each datagram of a SEND has the source and the protocol asked for, and the octets of its data are the request's. -/
private theorem sent4_octets {cfg : HostConfig} {paths paths' : HostPaths} {now clock mtu : Nat} {req : Send} {floor : Bool}
    {hop : List UInt8} {wire : List Ipv4Datagram} (sent : Ipv4SendAtLimit cfg paths now clock req mtu floor (.sent hop wire) paths')
    {dg : Ipv4Datagram} (there : dg ∈ wire) :
    natBytes 4 dg.header.src.toNat = req.source ∧ dg.header.protocol.toNat = req.protocol ∧
      ∀ (j : Nat) (b : UInt8), dg.payload[j]? = some b → req.payload[dg.header.fragmentOffset.toNat * 8 + j]? = some b := by
  obtain ⟨d, ⟨built, -⟩, whole⟩ := sent
  obtain ⟨-, sourceLen, -, source, -, protocol, -, -, -, -, start, payload, -⟩ := built
  suffices same : dg.header.src = d.header.src ∧ dg.header.protocol = d.header.protocol ∧
      ∀ (j : Nat) (b : UInt8), dg.payload[j]? = some b → d.payload[dg.header.fragmentOffset.toNat * 8 + j]? = some b from
    ⟨by rw [same.1, source, natBytes_addr4 _ sourceLen], by rw [same.2.1, protocol], payload ▸ same.2.2⟩
  rcases whole with ⟨-, one⟩ | ⟨-, -, -, -, -, one⟩ | ⟨-, cut⟩
  · obtain rfl := List.mem_singleton.mp (one ▸ there); exact ⟨rfl, rfl, fun j b at_ => by simpa [start] using at_⟩
  · obtain rfl := List.mem_singleton.mp (one ▸ there); exact ⟨rfl, rfl, fun j b at_ => by simpa [start] using at_⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp there
    obtain ⟨-, -, -, offset, -, -, -, -, -, -, -, -, -, protocol, source, -⟩ := cut.fields.per_fragment i dg at_
    refine ⟨source, protocol, fun j b here => ?_⟩
    rw [offset, start, Nat.zero_mul, Nat.zero_add, ← cut.fields.data_joined]
    have := joined_byte (l := wire.map Ipv4Datagram.payload) (by rw [List.getElem?_map, at_]; rfl) here
    rwa [← List.map_take, List.map_map] at this

variable {c₀ : Config} {st st' : IpEvolvedState} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {f : StackBoundary.Frame}

/-- What the host sends in an event inside it goes to an address of its own. -/
theorem IpNativeRoutedStep.to_self (step : IpNativeRoutedStep c₀ st (.inHost now ev taken) st') {address : List UInt8}
    (to_ : sentTo ev = some address) : st.ToSelf c₀ now address := by
  obtain ⟨-, -, -, ⟨_, self, about⟩, -⟩ := step
  rcases about with is | ⟨is, -⟩
  · exact Option.some.inj (to_.symm.trans is) ▸ self
  · cases ev <;> cases to_ <;> cases is

/-- **A TCP packet inside such a host is of a SEND to the host**, and what it holds is the request's. -/
theorem tcp_inside_octets (step : IpNativeRoutedStep c₀ st (.inHost now ev taken) st') (owed : ∀ f ∈ st.q.owed, NotTcp f.bytes)
    (plain : st.anyIp = false) (none_ : st.q.six.held = []) (down : .frame f ∈ ipEvolvedDown c₀ (.normal ev))
    (tcp : v4Protocol f.bytes = 6) : ∃ req, .send req ∈ ipEvolvedAbove c₀ (.normal ev) ∧ st.ToSelf c₀ now req.destination ∧
      req.source = source4 f.bytes ∧ req.protocol = 6 ∧
      ∀ (i : Nat) (b : UInt8), (piece4 f.bytes).byteAt i = some b → req.payload[i]? = some b := by
  cases ev with
  | send4 _ _ req r frames =>
    obtain ⟨_, there, same⟩ := List.mem_map.mp down
    cases same
    obtain ⟨_, _, move, -⟩ := step.inside
    obtain ⟨-, _, sent, hands, -⟩ := move.step
    cases r with
    | sent hop wire =>
      obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem there
      obtain ⟨_, -, sent⟩ := sent
      have small : i < wire.length := hands.1 ▸ inside
      obtain ⟨-, encodes, -⟩ := hands.2 (wire[i], frames[i])
          (List.mem_iff_getElem.mpr ⟨i, by simp [small, inside], List.getElem_zip⟩)
      obtain ⟨source, protocol, octets⟩ := sent4_octets sent (List.getElem_mem small)
      obtain ⟨-, -, -, -, offset, payload⟩ := meaning4_reads encodes.2.2.2.2
      refine ⟨req, List.mem_singleton_self _, step.to_self rfl, source.symm.trans
          (IpLayerOwedSource.encodes4_source encodes).2.symm,
        protocol.symm.trans ((meaning4_kind encodes.2.2.2.2).1.trans tcp), fun j b at_ => ?_⟩
      unfold Fragment.byteAt at at_
      split at at_
      · rename_i after
        have := octets _ _ ((congrArg (·[_]?) payload).trans at_)
        rw [offset, Nat.mul_comm] at this
        exact (congrArg (req.payload[·]?) (Nat.add_sub_cancel' after)).symm.trans this
      · cases at_
    | _ => rw [show frames = [] from hands] at there; cases there
  | send6 _ req =>
    obtain ⟨_, _, move, -⟩ := step.inside
    obtain ⟨-, -, -, -, -, _, _, ⟨rfl, -⟩ | ⟨_, -, built, -⟩ | ⟨-, -, _, _, _, _, _, built, -⟩, -⟩ := move.step
    · cases down
    all_goals exact absurd (((step.to_self rfl).four plain none_).symm.trans built.2.2.1) (by decide)
  | out =>
    cases List.mem_singleton.mp down
    exact absurd tcp (tcp_not_owed step owed plain none_)
  | _ => obtain _ | ⟨_, ⟨⟩⟩ := down

end IpLayerTop
