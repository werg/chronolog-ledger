// TODO(upstream: export @chronolog/prolly and kernel CBOR from @chronolog/peer-session; then import them
// and delete ./chronolog-prolly, ./chronolog-kernel and this alias target).
// The vendored prolly copy imports only CAS types from `@chronolog/records`; the tarball exports them.
export type { CasNode, CasPartition, ContentAddressedStore } from '@chronolog/peer-session/kernel'
