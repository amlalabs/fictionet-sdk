import FictionetLayerLink
import LinkNdOptionRead
import LinkStationSend

/-! # Facts `ndwire.read` needs about an accepted Neighbor Discovery message

`ndwire.read` reads through a view whose configured MTU is Ethernet's 1500
(`ndwire.read_with_mtu ... nd.MAX_ETHERNET_MTU`), records every MTU option the
codec delivers, and reads a Nonce option's six octets from the message.

* `receives_configured_max`: a receiver configured with MTU 1500 allows the
  same outcomes as one with no configured MTU (RFC 2464 section 2 ignores an
  MTU option above 1500 either way).
* `accept_options`: every option a host accepts is not one it must ignore
  and is one of the message's options.
* `options_unrecognized_length`: an unrecognized option of a valid message
  has a body of at least six octets (Length is at least 1, RFC 4861 4.6).
* `nonce_at_ok`: `ndwire.nonce_at` succeeds when a six-octet span lies inside
  the packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerReceiveNd

theorem mustIgnore_configured_max (rx : _root_.Link.Nd.Receiver) (h : rx.configuredMtu = none) :
    _root_.Link.Nd.mustIgnore { rx with configuredMtu := some 1500 } =
      _root_.Link.Nd.mustIgnore rx := by
  funext o
  cases o with
  | mtu v =>
    simp only [_root_.Link.Nd.mustIgnore, h, _root_.Link.Nd.maxEthernetMtu]
    cases (rx.role == .host && decide (v < _root_.Link.Nd.minLinkMtu)) <;>
      by_cases hv : 1500 < v <;> simp [hv]
  | _ => rfl

theorem receives_configured_max (rx : _root_.Link.Nd.Receiver) (h : rx.configuredMtu = none)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (out : _root_.Link.Nd.Outcome)
    (hr : _root_.Link.Nd.Receives { rx with configuredMtu := some 1500 } ip icmp out) :
    _root_.Link.Nd.Receives rx ip icmp out := by
  unfold _root_.Link.Nd.Receives at hr ⊢
  rw [mustIgnore_configured_max rx h] at hr
  exact hr

theorem accept_options (rx : _root_.Link.Nd.Receiver) (ip : _root_.Link.Nd.IpFields)
    (icmp : _root_.Link.Bytes) (b : _root_.Link.Nd.Body) (os : List _root_.Link.Nd.Option')
    (hr : _root_.Link.Nd.Receives rx ip icmp (.accept b os)) (host : rx.role = .host) :
    ∀ o ∈ os, _root_.Link.Nd.mustIgnore rx o = false ∧
      ∃ m, _root_.Link.Nd.Valid rx ip icmp m ∧ o ∈ m.options := by
  intro o mem
  obtain ⟨-, hr⟩ := hr
  rw [ite_eq_right_of_eq_false _ _ (by rw [host]; simp)] at hr
  rcases hr with ⟨-, hd⟩ | ⟨m, hv, ⟨ign, -, hout⟩ | ⟨-, hd⟩⟩
  · cases hd
  · cases hout
    rw [List.mem_filter] at mem
    obtain ⟨used, keep⟩ := mem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
    refine ⟨keep.1.2, m, hv, ?_⟩
    exact List.mem_of_mem_filter used
  · cases hd

theorem scanOptions_body (b : _root_.Link.Bytes) :
    ∀ o ∈ (_root_.Link.Nd.scanOptions b).1, 1 ≤ o.len ∧ o.body.length = 8 * o.len - 2 := by
  induction h : b.length using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    intro o mem
    rw [_root_.Link.Nd.scanOptions_eq] at mem
    match b, mem with
    | t :: l :: rest, mem =>
      simp only at mem
      split at mem
      · simp at mem
      · split at mem
        · simp at mem
        · rename_i zero short
          rcases List.mem_cons.mp mem with same | later
          · subst same
            simp only [List.length_take]
            constructor
            · omega
            · omega
          · exact ih _ (by simp at h ⊢; omega) _ rfl o later

theorem interpret_unrecognized (o : _root_.Link.Nd.RawOption) (t : Nat) (body : _root_.Link.Bytes)
    (h : _root_.Link.Nd.interpret o = .unrecognized t body) : body = o.body := by
  unfold _root_.Link.Nd.interpret at h
  simp only at h
  split_ifs at h
  cases h
  rfl

theorem options_unrecognized_length (rx : _root_.Link.Nd.Receiver) (ip : _root_.Link.Nd.IpFields)
    (icmp : _root_.Link.Bytes) (m : _root_.Link.Nd.Message) (hv : _root_.Link.Nd.Valid rx ip icmp m)
    (t : Nat) (body : _root_.Link.Bytes) (mem : .unrecognized t body ∈ m.options) :
    6 ≤ body.length := by
  obtain ⟨-, k, -, -, -, hd⟩ := hv
  unfold _root_.Link.Nd.decodeFields at hd
  split_ifs at hd
  split at hd
  · rename_i os hp
    cases hd
    obtain ⟨raw, rawMem, hraw⟩ := List.mem_map.mp mem
    have hb := interpret_unrecognized raw t body hraw
    unfold _root_.Link.Nd.parseOptions at hp
    split at hp
    · rename_i os' hs
      cases hp
      have := scanOptions_body _ raw (by rw [hs]; exact rawMem)
      rw [hb]; omega
    · cases hp
  · cases hd

theorem nonce_at_loop_ok (p : Slice U8) (at' : Usize) (value : U64) (i : Usize)
    (hi : i.val ≤ 6) (fits : at'.val + 6 ≤ p.val.length) :
    ndwire.nonce_at_loop p at' value i ⦃ _ => True ⦄ := by
  induction h : 6 - i.val generalizing value i with
  | zero =>
    rw [ndwire.nonce_at_loop]
    have : ¬ i < 6#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    rw [ndwire.nonce_at_loop]
    have hlt : i < 6#usize := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hlen := p.property
    repeat step

theorem nonce_at_ok (p : Slice U8) (message start «end» : Usize)
    (fits : start.val ≠ 0 → start.val ≤ «end».val → «end».val - start.val = 6 →
      message.val + «end».val ≤ p.val.length) :
    ∃ r, ndwire.nonce_at p message start «end» = ok r := by
  have hspec : ndwire.nonce_at p message start «end» ⦃ _ => True ⦄ := by
    unfold ndwire.nonce_at
    split
    · simp
    · rename_i h0
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h0
      have hle : start.val ≤ «end».val := by scalar_tac
      have hnz : start.val ≠ 0 := by intro e; apply h0.1; scalar_tac
      step
      split
      · simp
      · rename_i h6
        have hfit := fits hnz hle (by simp at h6; scalar_tac)
        have hlen := p.property
        step
        exact nonce_at_loop_ok p «at» 0#u64 0#usize (by simp) (by scalar_tac)
  obtain ⟨r, hr, -⟩ := LinkStationSend.ok_of_spec hspec
  exact ⟨r, hr⟩

end LinkLayerReceiveNd
