import LinkLayer.Lemmas.PlainFrame
import LinkLayer.Record.Clause.Calls

/-! # A frame of the least length carries no Neighbor Discovery message -/

open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerArp

theorem nd_wire_len_gt_60 {maxMtu : Nat} {s : Sender} {cause : Cause} {body : Body}
    {opts : List RawOption} {ip : IpFields} {icmp : _root_.Link.Bytes}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (h : EncodesInEthernetUpTo maxMtu s cause body opts ip icmp r w) :
    60 < w.length := by
  obtain ⟨hend, -, -, heth, pkt, hbody, hpm, -⟩ := h
  obtain ⟨-, -, -, -, -, pad, -, hwire⟩ := heth
  have hhdr_ge : 14 ≤ (_root_.Link.Eth.header r).length := by
    unfold _root_.Link.Eth.header
    cases r.tag <;> cases r.body <;> simp [List.length_append] <;> omega
  have hpkt_ge : 40 + icmp.length ≤ pkt.length := by
    obtain ⟨h, payload, _, hpkt, hlen, -, -, -, -, -, -, hpay, -⟩ := hpm
    rw [hpkt, List.length_append, hlen, hpay]
    omega
  have hicmp_ge : 8 ≤ icmp.length := by
    obtain ⟨-, -, -, hge, -⟩ := hend
    have hk : 8 ≤ body.kind.fixedLen := by
      cases body <;> simp [_root_.Link.Nd.Body.kind, _root_.Link.Nd.Kind.fixedLen]
    omega
  have hdata : r.body.data = pkt := by rw [hbody]; rfl
  rw [hwire, hdata, List.length_append, List.length_append]
  omega

/-- A run that hands down only frames of the least length sends no Neighbor Solicitation. -/
theorem plainFrame_of_short {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (below : es.flatMap (_root_.Link.Calls.rfc c).below = [])
    (short : ∀ w, .frame w ∈ es.flatMap (_root_.Link.Calls.rfc c).down → w.length ≤ 60) : ∀ e ∈ es, PlainFrame e := by
  induction runs with
  | nil _ => exact fun _ none_ => absurd none_ List.not_mem_nil
  | snoc _ step ih =>
    rw [List.flatMap_append] at below short
    obtain ⟨below, none_⟩ := List.append_eq_nil_iff.mp below
    intro e there
    rcases List.mem_append.mp there with before | last
    · exact ih below (fun w inside => short w (List.mem_append_left _ inside)) e before
    · cases List.mem_singleton.mp last
      unfold PlainFrame
      split
      · cases none_
      · cases none_
      · obtain ⟨_, solicits⟩ := LinkStep.ns_iff.mp step
        exact absurd (short _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))))
          (Nat.not_le.mpr (nd_wire_len_gt_60 solicits.encodes))
      · trivial

end LinkLayerArp
