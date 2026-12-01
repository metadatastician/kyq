# SPDX-License-Identifier: MPL-2.0
# Build with Podman. Both bases are pinned by digest; the toolchain stage uses
# the same rustc as rust-toolchain.toml (1.99.1). Nothing is fetched from a
# distribution package repository: the build needs only the base registries
# and the crate sources named in Cargo.lock.
FROM docker.io/library/rust:1.99.1-slim-bookworm@sha256:f2c004e3d2d8b547e8cf7ffbc29205385f4e71d23e53e4e383065db5e9f822cd AS build
# The base already has 1.99.1; RUSTUP_TOOLCHAIN stops rustup syncing the
# components rust-toolchain.toml lists (clippy, rustfmt) over the network.
ENV RUSTUP_TOOLCHAIN=1.99.1
WORKDIR /src
COPY . .
RUN cargo build --locked --release --bin kyq

# Debian 12 distroless "cc": glibc, libgcc and libstdc++, no shell or package
# manager. Runs as its nonroot user (65532).
FROM gcr.io/distroless/cc-debian12:nonroot@sha256:9dac0a79194e45a7da0158a9c6da57b217585af0786db3845d1f0ec1a0dd182f
COPY --from=build /src/target/release/kyq /usr/local/bin/kyq
USER 65532:65532
WORKDIR /work
ENTRYPOINT ["/usr/local/bin/kyq"]
CMD ["--help"]
