import IpRustIds
import IpRustNextHop

namespace IpRust
open Aeneas Aeneas.Std Result fictionet_engine_ip

variable {B : Type}

theorem failed_gateway_loop_frame {Q S F H : Usize}
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (g : fictionet_core.net.header.Address) :
    ∀ n (i : Usize), s.failed.len.val - i.val = n →
      engine.Ip.failed_gateway_loop { s with icmp := X, storage := Y } g i =
        engine.Ip.failed_gateway_loop s g i
  | n, i, hn => by
    conv_lhs => rw [engine.Ip.failed_gateway_loop]
    conv_rhs => rw [engine.Ip.failed_gateway_loop]
    simp only [types.Rows.impl.len, bind_ok]
    by_cases lt : i < s.failed.len
    · have ilt := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨j, hj, hv⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := failed_gateway_loop_frame s X Y g (n - 1) j (by omega)
      simp only [lt, ↓reduceIte, hj, bind_ok, rest]
    · simp only [lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

theorem failed_gateway_frame {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64)
    (g : fictionet_core.net.header.Address) :
    engine.Ip.failed_gateway inst { s with icmp := X, storage := Y } g =
      engine.Ip.failed_gateway inst s g := by
  exact failed_gateway_loop_frame s X Y g _ 0#usize rfl

theorem working_gateway_loop_frame {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64)
    (v : Bool) (bound : Usize) :
    ∀ n (i : Usize), bound.val - i.val = n →
      send.Ip.working_gateway_loop inst s.now Y s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted X s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config v bound i =
        send.Ip.working_gateway_loop inst s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config v bound i
  | n, i, hn => by
    conv_lhs => rw [send.Ip.working_gateway_loop]
    conv_rhs => rw [send.Ip.working_gateway_loop]
    by_cases lt : i < bound
    · have ilt := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨j, hj, hv⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := working_gateway_loop_frame inst s X Y v bound (n - 1) j (by omega)
      simp only [lt, ↓reduceIte, failed_gateway_frame inst s X Y, hj, bind_ok, rest]
    · simp only [lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

theorem working_gateway_frame {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64)
    (v : Bool) :
    send.Ip.working_gateway inst { s with icmp := X, storage := Y } v =
      send.Ip.working_gateway inst s v := by
  unfold send.Ip.working_gateway
  simp only [working_gateway_loop_frame inst s X Y v _ _ 0#usize rfl]

theorem default_gateway_frame {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64)
    (v : Bool) :
    send.Ip.default_gateway inst { s with icmp := X, storage := Y } v =
      send.Ip.default_gateway inst s v := by
  unfold send.Ip.default_gateway
  simp only [working_gateway_frame inst s X Y]

theorem route_loop_frame {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64)
    (dst : fictionet_core.net.header.Address) (tos : U8) :
    ∀ n (i : Usize), s.routes.len.val - i.val = n →
      engine.Ip.route_loop inst { s with icmp := X, storage := Y } dst tos i =
        engine.Ip.route_loop inst s dst tos i
  | n, i, hn => by
    conv_lhs => rw [engine.Ip.route_loop]
    conv_rhs => rw [engine.Ip.route_loop]
    simp only [types.Rows.impl.len, bind_ok]
    by_cases lt : i < s.routes.len
    · have ilt := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨j, hj, hv⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := route_loop_frame inst s X Y dst tos (n - 1) j (by omega)
      simp only [lt, ↓reduceIte, engine.Ip.route_at, hj, bind_ok, rest]
    · simp only [lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

theorem next_hop_frame {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (src dst : fictionet_core.net.header.Address) (tos : U8) :
    send.Ip.next_hop inst { s with icmp := X, storage := Y } src dst tos =
      send.Ip.next_hop inst s src dst tos := by
  have direct : send.Ip.direct inst { s with icmp := X, storage := Y } src dst =
      send.Ip.direct inst s src dst := rfl
  have route : engine.Ip.route inst { s with icmp := X, storage := Y } dst tos =
      engine.Ip.route inst s dst tos :=
    route_loop_frame inst s X Y dst tos _ 0#usize rfl
  unfold send.Ip.next_hop
  simp only [direct, route, default_gateway_frame inst s X Y]

theorem known_mtu_loop_frame {Q S F H : Usize}
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (src dst : fictionet_core.net.header.Address) (tos : U8) :
    ∀ n (i : Usize), s.paths.len.val - i.val = n →
      engine.Ip.known_mtu_loop { s with icmp := X, storage := Y } src dst tos i =
        engine.Ip.known_mtu_loop s src dst tos i
  | n, i, hn => by
    conv_lhs => rw [engine.Ip.known_mtu_loop]
    conv_rhs => rw [engine.Ip.known_mtu_loop]
    simp only [types.Rows.impl.len, bind_ok]
    by_cases lt : i < s.paths.len
    · have ilt := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨j, hj, hv⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := known_mtu_loop_frame s X Y src dst tos (n - 1) j (by omega)
      simp only [lt, ↓reduceIte, hj, bind_ok, rest]
    · simp only [lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

theorem emtu_s4_frame {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (src dst : U32) (tos : U8) :
    engine.Ip.emtu_s4 inst { s with icmp := X, storage := Y } src dst tos =
      engine.Ip.emtu_s4 inst s src dst tos := by
  unfold engine.Ip.emtu_s4 engine.Ip.known_mtu
  simp only [known_mtu_loop_frame s X Y _ _ tos _ 0#usize rfl]

theorem fresh_id_frame {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (src dst : U32) (protocol : U8) :
    send.Ip.fresh_id inst { s with icmp := X, storage := Y } src dst protocol =
      send.Ip.fresh_id inst s src dst protocol := by
  rfl

end IpRust

#print axioms IpRust.next_hop_frame
#print axioms IpRust.emtu_s4_frame
#print axioms IpRust.fresh_id_frame
