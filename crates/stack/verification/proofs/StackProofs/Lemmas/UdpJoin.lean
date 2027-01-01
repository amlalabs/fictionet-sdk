import StackProofs.Lemmas.UdpHandOff
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import LayerJoin.Reach

/-! # The UDP side of the whole-stack composition (no TCP)

`Machines.Calls.stack_reach_joined_ev` and `iface_reach_joined_ev` compose
transports that state their arrivals only for records with evidence they
declare (`arrivalEvidence`), given that every record the network layer hands
up has it (`HandsOff`). UDP's top theorem declares
`Udp.Host.udpArrivalEvidence`; TCP declares none. `ip_hands_udp_evidence`
gives the handoff fact from IP's relation (`StackUdpHandOff.udp_evidence_of_ip_up`,
through IP's `MeetsRfc.kept`), in the pair order the stack builds
(`Pair Tcp Udp`). `meetsRfc_strengthen_sizedDown_noUnit` sharpens a
transport's `sizedDown` and keeps its arrival evidence. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackHeadlineJoin

/-- Every record IP hands up, in every state IP's relation relates, has
TCP's evidence (none declared) and UDP's (`Udp.Host.udpArrivalEvidence`). -/
theorem ip_hands_udp_evidence {S : Type} {hosts : FictionetSpec.Ip.Host.Whole.Hosts}
    {choices : FictionetSpec.Ip.Host.Whole.Choices}
    {Rel : S → List FictionetSpec.Ip.Host.Whole.Ev → List StackUdpHandOff.IpHistEv → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h →
      Kept (FictionetSpec.Ip.Host.Whole.wholeAnyIds4 hosts choices) RfcFormIpReading.ipReading l h) :
    HandsOff (fun s h => ∃ l, Rel s l h)
      (fun x => evidenceOk (none : Option (StackUdpHandOff.IpUp → Prop)) x ∧
        evidenceOk (some Udp.Host.udpArrivalEvidence) x) :=
  fun _ _ _ ⟨_, rel⟩ handed => ⟨trivial, StackUdpHandOff.udp_evidence_of_ip_up kept rel handed⟩

theorem forall₂_append_singleton_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [a]) ys) : ∃ b, R a b := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons hab _ => exact ⟨_, hab⟩
  | cons _ _ ih =>
    cases h with
    | cons _ hrest => exact ih hrest

/-- Strengthen `sizedDown` for any top-of-stack transport (`NoUnit` above, `IpSend` below)
whose `Reading.down` equates emitted octet length with `rq.payload.val`. -/
theorem meetsRfc_strengthen_sizedDown_noUnit
    {S E B U W D Ab Rf Ur Q A N K : Type}
    {m : layer.Takes S
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab Rf Ur layer.NoUnit (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) N K}
    {api : Api S Q A} {r : Rfc E B U W D}
    {rd : Reading B U W D
      (Took (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) N)
      (Told Ab A N)
      (Asked layer.NoUnit Ur Q)
      (Item (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) Rf)}
    {bound : Nat}
    {back : Rf → fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) → Prop}
    {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab layer.NoUnit Ur (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) Rf Q A N) → Prop}
    {al : Bool} {ev : Option (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel (fun _ _ => True) (fun _ _ => True) al ev)
    (hdown : ∀ (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (octets : List U8) (o : D),
      rd.down (.unit rq octets) o → octets.length = rq.payload.val) :
    MeetsRfc m api r rd bound back backUp Rel
      (fun _ _ => True) (fun rq n => n = rq.payload.val) al ev where
  kept := hm.kept
  arrive := hm.arrive
  call := hm.call
  pull := hm.pull
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := fun {s l h} now rel => by
    obtain ⟨o, s', es, eprep, rel', hat, hsome, hnone⟩ := hm.prepare now rel
    refine ⟨o, s', es, eprep, rel', hat, fun hd ho => ?_, hnone⟩
    obtain ⟨hbd, -, hont, hemit, hunsent, hdef⟩ := hsome hd ho
    have hsz : hd.len.val = hd.requested.payload.val := by
      let dummy : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8) (by simp; scalar_tac)
      have hdummy : dummy.length = hd.len.val := by simp [dummy, Slice.length]
      obtain ⟨s'', out', es', -, hout'_len, rel'', -, -⟩ := hemit dummy hdummy
      have hkd := (hm.kept rel'').down
      rw [downs_append] at hkd
      obtain ⟨o', hrel_down⟩ := forall₂_append_singleton_right hkd
      have hlen := hdown hd.requested out'.val o' hrel_down
      have hout'_val : out'.val.length = hd.len.val := hout'_len
      omega
    exact ⟨hbd, hsz, hont, hemit, hunsent, hdef⟩
  unblocked := hm.unblocked
  wake := hm.wake
  progress := hm.progress

#print axioms ip_hands_udp_evidence
#print axioms meetsRfc_strengthen_sizedDown_noUnit

end StackHeadlineJoin
