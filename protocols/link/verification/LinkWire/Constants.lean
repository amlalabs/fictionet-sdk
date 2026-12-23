import FictionetProtoLink

/-! # The values of the link protocols' constants -/

open Aeneas Aeneas.Std
open fictionet_proto_link

set_option autoImplicit false

namespace LinkWire

theorem hop_limit_eq : ndp.HOP_LIMIT = 255#u8 := by unfold ndp.HOP_LIMIT; rfl

theorem option_prefix_information_eq : ndp.option.PREFIX_INFORMATION = 3#u8 := by
  unfold ndp.option.PREFIX_INFORMATION; rfl

theorem all_nodes_eq : ndp.ALL_NODES = 338963523518870617245727861364146307073#u128 := by
  unfold ndp.ALL_NODES; rfl

theorem option_target_link_layer_eq : ndp.option.TARGET_LINK_LAYER = 2#u8 := by
  unfold ndp.option.TARGET_LINK_LAYER; rfl

theorem option_source_link_layer_eq : ndp.option.SOURCE_LINK_LAYER = 1#u8 := by
  unfold ndp.option.SOURCE_LINK_LAYER; rfl

theorem kind_router_solicitation_eq : ndp.kind.ROUTER_SOLICITATION = 133#u8 := by
  unfold ndp.kind.ROUTER_SOLICITATION; rfl

theorem kind_redirect_eq : ndp.kind.REDIRECT = 137#u8 := by unfold ndp.kind.REDIRECT; rfl

theorem option_nonce_eq : ndp.option.NONCE = 14#u8 := by unfold ndp.option.NONCE; rfl

theorem kind_neighbor_solicitation_eq : ndp.kind.NEIGHBOR_SOLICITATION = 135#u8 := by
  unfold ndp.kind.NEIGHBOR_SOLICITATION; rfl

theorem option_mtu_eq : ndp.option.MTU = 5#u8 := by unfold ndp.option.MTU; rfl

theorem option_redirected_header_eq : ndp.option.REDIRECTED_HEADER = 4#u8 := by
  unfold ndp.option.REDIRECTED_HEADER; rfl

end LinkWire
